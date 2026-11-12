#!/usr/bin/env python3
"""W25 (E3-26) final gate.  Usage: python3 proof/check.py [--jobs 32] [--workdir DIR]
(development aids that make the run PARTIAL: --only stage,stage,...  --stop-before-qcp; a partial run never reports passed=true and never exits 0)

Runs from an empty work directory and writes <workdir>/status.json (full command line, every gate result, passed, partial).
Exit codes: 0 = complete run, all gates PASS; 3 = a gate failed, was blocked or is missing; 4 = partial run without failure; 2 = usage.
There is no --update* switch: the check never rewrites package files, expectations or the ledger.
Gates (all must PASS for rc=0):
  G1 identity      impl/ sha256 equal to ledger.json and to benchmark/XNNPACK 867d5a34 (verbatim originals)
  G2 lowering      the repo rule tool (sha256 of rvv_ptr_lower.py and config-neon-xc.json from ledger.json) lowers both preprocessed
                   kernel units (x86: shim + gcc -E + tool; NEON: shim + gcc -E + tool --config config-neon-xc.json); output is
                   byte-identical to proof/lowered/ ; the QCP unit sources are generated from it by proof/gen/mk_*_unit.py
  G3 package       every file of the package trees (including difftest/) is hash-pinned in ledger.json (no extra, no missing)
  G4 lane-layer    contracts/ + proof/bridge + proof/qcp + spec/observation.v compiled from an empty directory; no Admitted/Axiom/
                   Parameter/admit in the compiled sources
  G5 lane theorem  Print Assumptions of neon_avx_run_eq and witness_equal: whitelisted axioms only; Witness.v compiles
  G6 contracts     intrinsic contract libraries hash-identical to ledger.json; differential-test evidence hash pinned
  G7 closure       every callee of the three QCP units is an intrinsic of the contract libraries (prototype with contract, no body),
                   qcp_assert, or a kernel function with a proven body whose DECLARATION (return type, name, parameter list) and contract
                   text in the equivalence unit equal the kernel unit's (whitespace-normalised, nothing else);
                   no function with a body other than the kernel in the preprocessed units (no trivial forwarders occur)
  G8 qcp           qcp symbolic execution of the AVX2 unit, the NEON unit and the equivalence unit (spec.c) rc=0
  G9 vc-proofs     every VC of the three units has a Qed proof compiled against the freshly generated goal file; Print Assumptions
                   of every VC only mentions whitelisted axioms (proof/assumptions-allowlist.STANDARD.txt)
  G10 b1-scan      scan_goal.py over all goal files: 0 VCs with duplicate-address left-hand sides
  G11 witness      non-emptiness: Witness.v instance of the preconditions of `equivalent` (concrete params and inputs)
  G12 difftest-rerun  the differential test of the named Coq lane functions against the real instructions is RERUN (gen.py regenerates
                   the C harnesses and the Coq data files D_*.v, host AVX2 and qemu-aarch64 run the real intrinsics, coqc evaluates the
                   named functions); per-function hashes must equal the pinned result.json and the regenerated sources the pinned sha256
  G13 cex-original the main result "NEON != AVX2 outside the init image" is reproduced on the ORIGINAL kernels (impl/): AVX2 native,
                   NEON under qemu-aarch64, five builds; output bytes compared with difftest/cex-expected.json and cex.json
  G14 gate-selftest mutation checks of the gate functions: a one-character change of a callee contract, signature or name, a library
                   file, the difftest result or the cex expectation must be detected (and a whitespace-only change must not be)
"""
import argparse, hashlib, importlib.util, json, os, platform, re, shlex, shutil, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REPO = "/srv/home/yuechunsun/tools/lean"
ENV = REPO + "/.local/qcp/env-exec.sh"
FLAGSJ = REPO + "/.local/qcp/runtime/coq-flags.json"
TOOL = REPO + "/tools/rvv_ptr_lower"
SCAN = REPO + "/build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py"
XNN = REPO + "/benchmark/XNNPACK/src/qs8-vadd/gen/"
NEON_FN = "xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32"
AVX_FN = "xnn_qs8_vadd_minmax_ukernel__avx2_mul32_ld64_u16"
MEM_COQ = 34359738368
MEM_QCP = 103079215104
PKG_TREES = ["spec.c", "spec", "contracts", "difftest", "proof/bridge", "proof/qcp", "proof/gen", "proof/lowered",
            "proof/assumptions-allowlist.STANDARD.txt"]
EXPECTED_GATES = ["G1 identity", "G2 lowering", "G3 package", "G4 lane-layer", "G5 lane theorem", "G6 contracts", "G7 closure", "G8 qcp",
                  "G9 vc-proofs", "G10 b1-scan", "G11 witness", "G12 difftest-rerun", "G13 cex-original", "G14 gate-selftest"]
results = {}
lock = threading.Lock()


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def gate(name, status, msg=""):
    with lock:
        results[name] = (status, msg)
        print("[%s] %s %s" % (status, name, msg), flush=True)


def run(cmd, timeout, cwd=None, mem=None, log=None):
    pre = ["timeout", str(timeout)]
    if mem:
        pre += ["prlimit", "--as=%d" % mem]
    r = subprocess.run(pre + cmd, cwd=cwd, capture_output=True, text=True)
    out = r.stdout + r.stderr
    if log:
        with open(log, "w") as fh:
            fh.write(out + "\nrc=%d\n" % r.returncode)
    return r.returncode, out


def coq_flags():
    return json.load(open(FLAGSJ))["flags"][3:]


def pkg_files():
    out = {}
    for t in PKG_TREES:
        p = os.path.join(ROOT, t)
        if os.path.isfile(p):
            out[t] = sha(p)
            continue
        for d, ds, fs in os.walk(p):
            ds[:] = [x for x in ds if x != "__pycache__"]
            for f in fs:
                if f.endswith((".pyc", ".vo", ".vok", ".vos", ".glob", ".o", ".aux")):
                    continue
                full = os.path.join(d, f)
                out[os.path.relpath(full, ROOT)] = sha(full)
    return out


def allowlist():
    allow = set()
    for line in open(os.path.join(HERE, "assumptions-allowlist.STANDARD.txt")):
        line = line.split("#")[0].strip()
        if line:
            allow.add(line.split()[0])
    return allow


def assumption_names(text):
    names = set(re.findall(r"^([A-Za-z_][A-Za-z0-9_.']*) :", text, re.M))
    names.discard("Axioms")
    return names


def check_assumptions(text, allow, expect_blocks):
    blocks = len(re.findall(r"^Axioms:|^Closed under the global context", text, re.M))
    extra = sorted(n for n in assumption_names(text) if n not in allow)
    return blocks == expect_blocks and not extra, blocks, extra


# ---------------------------------------------------------------- G1, G2, G3
def g1(ledger):
    bad = [f for f, h in ledger["impl_sha256"].items() if sha(os.path.join(ROOT, "impl", f)) != h]
    for f, h in ledger["impl_sha256"].items():
        if os.path.exists(XNN + f) and sha(XNN + f) != h:
            bad.append(f + " (differs from benchmark/XNNPACK)")
    extra = sorted(set(os.listdir(os.path.join(ROOT, "impl"))) - set(ledger["impl_sha256"]))
    bad += ["unlisted impl file " + f for f in extra]
    gate("G1 identity", "FAIL" if bad else "PASS", ", ".join(bad) if bad else "%d originals match ledger and XNNPACK 867d5a34" % len(ledger["impl_sha256"]))


def g2(ledger, work):
    tv = ledger["tool"]
    msgs = []
    if sha(TOOL + "/rvv_ptr_lower.py") != tv["rvv_ptr_lower_py_sha256"]:
        msgs.append("rvv_ptr_lower.py sha256 differs from ledger")
    if sha(TOOL + "/config-neon-xc.json") != tv["config_neon_xc_sha256"]:
        msgs.append("config-neon-xc.json sha256 differs from ledger")
    if msgs:
        gate("G2 lowering", "FAIL", "; ".join(msgs))
        return False
    pp = os.path.join(work, "pp")
    os.makedirs(pp)
    jobs = [("x86", "qs8-vadd-minmax-avx2-mul32-ld64-u16.c", "include-x86", AVX_FN, "unit-avx", []),
            ("neon", "qs8-vadd-minmax-neon-ld64-u32.c", "include", NEON_FN, "unit-neon", ["--config", TOOL + "/config-neon-xc.json"])]
    for isa, src, inc, fn, unit, extra in jobs:
        d = os.path.join(pp, isa)
        os.makedirs(d)
        open(os.path.join(d, unit + ".c"), "w").write('#include "%s"\n' % src)
        rc, out = run(["gcc", "-E", "-P", "-CC", "-nostdinc", "-I", os.path.join(ROOT, "contracts", inc), "-I", os.path.join(ROOT, "impl"),
                       unit + ".c", "-o", unit + ".i"], 300, cwd=d)
        if rc:
            gate("G2 lowering", "FAIL", "gcc -E %s rc=%d %s" % (isa, rc, out[:300]))
            return False
        rc, out = run(["python3", TOOL + "/rvv_ptr_lower.py", "--isa", isa, "--preprocessed"] + extra +
                      ["--entry", fn, "--out-dir", "out", unit + ".i"], 600, cwd=d, log=os.path.join(d, "tool.log"))
        if rc:
            gate("G2 lowering", "FAIL", "tool %s rc=%d: %s" % (isa, rc, out.strip().splitlines()[0] if out.strip() else ""))
            return False
        for f in sorted(os.listdir(os.path.join(d, "out"))):
            ref = os.path.join(ROOT, "proof", "lowered", isa, f)
            if not os.path.exists(ref) or sha(ref) != sha(os.path.join(d, "out", f)):
                msgs.append("%s/%s differs from proof/lowered" % (isa, f))
        ref_files = set(os.listdir(os.path.join(ROOT, "proof", "lowered", isa)))
        msgs += ["proof/lowered/%s/%s not produced by the tool" % (isa, f) for f in sorted(ref_files - set(os.listdir(os.path.join(d, "out"))))]
        # no function with a body other than the kernel in the preprocessed unit (no forwarders to certify)
        text = re.sub(r"/\*.*?\*/", "", open(os.path.join(d, unit + ".i")).read(), flags=re.S)
        depth, defs, i, start = 0, [], 0, 0
        for m in re.finditer(r"[{};]", text):
            c = m.group(0)
            if c == "{":
                if depth == 0:
                    head = text[start:m.start()]
                    if re.search(r"\)\s*$", head):
                        defs.append(re.findall(r"([A-Za-z_]\w*)\s*\(", head)[0])
                depth += 1
            elif c == "}":
                depth -= 1
                if depth == 0:
                    start = m.end()
            elif c == ";" and depth == 0:
                start = m.end()
        if defs != [fn]:
            msgs.append("%s: preprocessed unit has function bodies %s (expected only %s)" % (isa, defs, fn))
    gate("G2 lowering", "FAIL" if msgs else "PASS", "; ".join(msgs) if msgs else "x86 and NEON (config-neon-xc) lowered; byte-identical to proof/lowered; only the kernel has a body")
    return not msgs


def g3(ledger):
    cur = pkg_files()
    led = ledger["package_sha256"]
    bad = ["%s differs" % k for k in sorted(led) if k in cur and cur[k] != led[k]]
    bad += ["%s missing" % k for k in sorted(led) if k not in cur]
    bad += ["%s not in ledger" % k for k in sorted(cur) if k not in led]
    gate("G3 package", "FAIL" if bad else "PASS", "; ".join(bad[:8]) if bad else "%d package files pinned in ledger.json" % len(cur))
    return not bad


# ---------------------------------------------------------------- G4, G5, G6: lane layer
def lane_layer(args, ledger, work, allow):
    lib = os.path.join(work, "lib")
    os.makedirs(lib)
    srcs = {}
    for d in ["contracts/common", "contracts/avx", "contracts/neon", "proof/bridge", "proof/qcp"]:
        for f in sorted(os.listdir(os.path.join(ROOT, d))):
            if f.endswith(".v") and "_strategy_" not in f:
                srcs[f[:-2]] = os.path.join(ROOT, d, f)
    for m, p in srcs.items():
        shutil.copy(p, os.path.join(lib, m + ".v"))
    forbidden = []
    gen_ud = os.path.join(work, "NeonUd.regen.v")
    run(["python3", os.path.join(HERE, "gen", "gen_ud.py"), gen_ud], 120)
    if not os.path.exists(gen_ud) or open(gen_ud).read() != open(srcs["NeonUd"]).read():
        forbidden.append("NeonUd.v is not the output of proof/gen/gen_ud.py")
    for m, p in srcs.items():
        t = re.sub(r"\(\*.*?\*\)", "", open(p).read(), flags=re.S)
        for w in re.findall(r"\b(Admitted|Axiom|Parameter|Conjecture|admit|Abort)\b", t):
            forbidden.append("%s: %s" % (m, w))
    deps = {}
    for m in srcs:
        names = set()
        for line in open(os.path.join(lib, m + ".v")):
            mm = re.match(r"\s*(?:From\s+\S+\s+)?Require\s+(?:Import\s+|Export\s+)?(.*?)\.\s*$", line)
            if mm:
                names.update(x for x in mm.group(1).split() if x in srcs)
        deps[m] = names
    fl = coq_flags() + ["-R", ".", ""]
    done, failed, log = set(), [], {}

    def one(m):
        t = time.time()
        rc, out = run([ENV, "coqc"] + fl + [m + ".v"], 7200, cwd=lib, mem=MEM_COQ)
        log[m] = (rc, out, time.time() - t)
        return m, rc

    pending = set(srcs)
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        while pending and not failed:
            ready = [m for m in sorted(pending) if deps[m] <= done]
            if not ready:
                failed.append("dependency cycle")
                break
            for m, rc in ex.map(one, ready):
                pending.discard(m)
                (done.add(m) if rc == 0 else failed.append(m))
    with open(os.path.join(work, "coq-lib-build.log"), "w") as fh:
        for m, (rc, out, dt) in sorted(log.items()):
            fh.write("== %s rc=%d %.1fs\n%s\n" % (m, rc, dt, out))
    # Observation relation (logical path VektoSpec)
    obs = os.path.join(work, "obs")
    os.makedirs(obs)
    shutil.copy(os.path.join(ROOT, "spec", "observation.v"), os.path.join(obs, "Observation.v"))
    rc, out = run([ENV, "coqc"] + coq_flags() + ["-R", ".", "VektoSpec", "Observation.v"], 600, cwd=obs, mem=MEM_COQ)
    if rc:
        failed.append("Observation")
    gate("G4 lane-layer", "FAIL" if failed or forbidden else "PASS",
         ("failed: %s %s" % (failed, forbidden)) if (failed or forbidden) else "%d files + Observation compiled (%s), no Admitted/Axiom/Parameter/admit" % (len(done), os.path.join(work, "coq-lib-build.log")))
    if failed:
        gate("G5 lane theorem", "BLOCKED", "lane layer did not compile")
        return None
    ok, notes = True, []
    for mod, thm in [("Equivalence", "neon_avx_run_eq"), ("Witness", "witness_equal")]:
        text = log[mod][1]
        if "Closed under the global context" in text:
            notes.append("%s: closed" % thm)
            continue
        names = sorted(assumption_names(text))
        extra = [n for n in names if n not in allow]
        if extra or "Axioms:" not in text:
            ok = False
        notes.append("%s: %d whitelisted axioms, extra %s" % (thm, len(names), extra))
    gate("G5 lane theorem", "PASS" if ok else "FAIL", "; ".join(notes))
    gate("G11 witness", "PASS" if log["Witness"][0] == 0 else "FAIL", "Witness.v compiled (preconditions of equivalent satisfiable by concrete params and inputs; instantiated theorem; non-constant output)")
    return lib


def lib_problems(pinned, read_bytes):
    """contract library files whose bytes differ from the pinned sha256 (read_bytes: relative path -> bytes)"""
    return ["%s sha256 differs" % rel for rel, h in sorted(pinned.items()) if hashlib.sha256(read_bytes(rel)).hexdigest() != h]


def compare_difftest(fresh, stored, ev):
    """problems of a FRESH differential-test result (all functions, regenerated sources) against the pinned result and the ledger"""
    pr = []
    ff, sf = fresh.get("functions", {}), stored["functions"]
    if fresh.get("N") != ev["cases_per_function"] or stored["N"] != ev["cases_per_function"]:
        pr.append("N differs from ledger (%s / %s / %s)" % (fresh.get("N"), stored["N"], ev["cases_per_function"]))
    if set(ff) != set(sf) or len(ff) != ev["functions"]:
        pr.append("function set differs (%d fresh, %d pinned, %d in ledger)" % (len(ff), len(sf), ev["functions"]))
    for fn in sorted(set(ff) & set(sf)):
        a, b = ff[fn], sf[fn]
        if not a.get("ok") or a.get("coq") is None or a.get("coq_rc") != 0:
            pr.append("%s: fresh run does not agree with the real instruction (coq=%s hw=%s)" % (fn, a.get("coq"), a.get("hw")))
        if a.get("coq") != b.get("coq") or a.get("hw") != b.get("hw"):
            pr.append("%s: fresh hashes differ from the pinned result" % fn)
    if fresh.get("mismatches") != 0:
        pr.append("fresh run has %s mismatches" % fresh.get("mismatches"))
    gen_exp = ev.get("generated_sha256")
    if not gen_exp:
        pr.append("ledger has no generated_sha256 of the regenerated difftest sources")
    elif fresh.get("generated_sha256") != gen_exp:
        pr.append("regenerated harness / Coq data files differ from the pinned sha256 (%s)" % sorted(
            k for k in set(gen_exp) | set(fresh.get("generated_sha256", {})) if gen_exp.get(k) != fresh.get("generated_sha256", {}).get(k))[:6])
    return pr


def g6(ledger):
    probs = lib_problems(ledger["contract_libs_sha256"], lambda rel: open(os.path.join(ROOT, rel), "rb").read())
    ev = ledger["difftest_evidence"]
    if sha(os.path.join(ROOT, ev["path"])) != ev["sha256"]:
        probs.append("difftest result.json sha256 differs")
    else:
        d = json.load(open(os.path.join(ROOT, ev["path"])))
        if not all(v.get("ok") for v in d["functions"].values()):
            probs.append("pinned difftest result has a mismatch")
        if not (len(d["functions"]) == ev["functions"] and d["N"] == ev["cases_per_function"]):
            probs.append("difftest size differs from ledger")
    gate("G6 contracts", "FAIL" if probs else "PASS", "; ".join(probs) if probs else
         "contract libraries hash-identical to ledger; pinned differential-test result (%d functions x %d cases, 0 mismatches; reproduced by G12)" % (ev["functions"], ev["cases_per_function"]))


def g12_difftest(args, ledger, work):
    ev = ledger["difftest_evidence"]
    d = os.path.join(work, "difftest-rerun")
    os.makedirs(d)
    t = time.time()
    rc, out = run(["python3", os.path.join(ROOT, "contracts", "difftest", "run.py"), str(ev["cases_per_function"]), "--jobs", str(args.jobs), "--outdir", d],
                  7200, log=os.path.join(d, "run.log"))
    rp = os.path.join(d, "result.json")
    if not os.path.exists(rp):
        gate("G12 difftest-rerun", "FAIL", "rerun produced no result.json (rc=%d): %s" % (rc, out[-300:]))
        return
    fresh = json.load(open(rp))
    pr = compare_difftest(fresh, json.load(open(os.path.join(ROOT, ev["path"]))), ev)
    nd = len([f for f in os.listdir(os.path.join(d, "gen")) if f.startswith("D_") and f.endswith(".v")])
    if nd != ev["functions"]:
        pr.append("%d regenerated D_*.v files, expected %d" % (nd, ev["functions"]))
    gate("G12 difftest-rerun", "FAIL" if pr else "PASS", "; ".join(pr[:6]) if pr else
         "rerun of %d functions x %d cases (regenerated C harnesses and %d Coq data files; host AVX2 -O0/-O1, qemu-aarch64 NEON): hashes equal the pinned result, 0 mismatches, %.0fs" % (
             ev["functions"], ev["cases_per_function"], nd, time.time() - t))


# ---------------------------------------------------------------- G13: the main result on the original kernels
def load_cexlib():
    spec = importlib.util.spec_from_file_location("cexlib", os.path.join(ROOT, "difftest", "cexlib.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def cex_problems(L, results, exp_list, cex_list):
    """compares reproduced cases with difftest/cex-expected.json and difftest/cex.json"""
    pr = []
    if [e["label"] for e in exp_list] != [c["label"] for c in cex_list] or len(results) != len(exp_list):
        return ["case lists differ between cex-expected.json, cex.json and the reproduction"]
    for got, exp, rec in zip(results, exp_list, cex_list):
        pr += ["%s: %s" % (rec["label"], p) for p in L.compare_case(got, exp, rec)]
    if not any(e["must_differ"] for e in exp_list):
        pr.append("no counterexample recorded")
    return pr


def g13_cex(ledger, work):
    L = load_cexlib()
    d = os.path.join(work, "cex-original")
    os.makedirs(d)
    exp = json.load(open(os.path.join(ROOT, "difftest", "cex-expected.json")))
    cex = json.load(open(os.path.join(ROOT, "difftest", "cex.json")))
    try:
        bins = L.build(os.path.join(ROOT, "impl"), os.path.join(ROOT, "difftest", "dt.c"), d)
        results = [L.run_case(bins, rec["params"], d) for rec in cex]
    except RuntimeError as e:
        gate("G13 cex-original", "FAIL", str(e)[:400])
        return
    pr = cex_problems(L, results, exp, cex)
    with open(os.path.join(d, "reproduced.json"), "w") as fh:
        json.dump([{"label": r["label"], "params": r["params"], "reproduced": g} for r, g in zip(cex, results)], fh, indent=1)
    nd = [r["label"] for r, g in zip(cex, results) if g["first_diff"]]
    retries = sum(g["retries"] for g in results)
    gate("G13 cex-original", "FAIL" if pr else "PASS", "; ".join(pr[:5]) if pr else
         "original kernels (impl/, %d builds: AVX2 native -O0/-O2/-O3, NEON qemu-aarch64 -O0/-O2): %d of %d records differ outside the init image (%s); the other %d agree; outputs byte-identical to cex-expected.json%s" % (
             len(L.AVX_LEVELS) + len(L.NEON_LEVELS), len(nd), len(cex), "; ".join(x.split(" only")[0] for x in nd), len(cex) - len(nd),
             ("; %d qemu retries" % retries) if retries else ""))


# ---------------------------------------------------------------- units
def load_gen(name):
    import importlib.util
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, "gen", name + ".py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def kernel_decl(text, fn):
    """(return type, name, parameter list, contract) of the single declaration/definition of `fn` in a QCP unit, whitespace-normalised
    and nothing else; None when `fn` has no contract or is declared more than once."""
    ms = re.findall(r"^([A-Za-z_][\w \t\*]*?)\b(%s)\s*\(([^)]*)\)\s*(/\*@.*?\*/)" % re.escape(fn), text, re.S | re.M)
    if len(ms) != 1:
        return None
    return tuple(re.sub(r"\s+", " ", x).strip() for x in ms[0])


def callee_contract_problems(kernel_texts, fns=None):
    """kernel_texts: unit name -> kernel.c text.  Every called kernel in the equivalence unit must have exactly the same declaration
    (return type, name, parameter list) and contract text as in its own proven unit."""
    msgs = []
    for fn, un in ((NEON_FN, "neon"), (AVX_FN, "avx")):
        a, b = kernel_decl(kernel_texts[un], fn), kernel_decl(kernel_texts["equiv"], fn)
        if a is None or b is None:
            msgs.append("%s: declaration with contract not found exactly once (kernel unit: %s, equivalence unit: %s)" % (fn, a is not None, b is not None))
        elif a != b:
            part = [n for n, x, y in zip(("return type", "name", "parameter list", "contract"), a, b) if x != y]
            msgs.append("%s: %s in the equivalence unit differs from the proven kernel unit" % (fn, ", ".join(part)))
    return msgs


def prototypes_with_contract(text):
    return set(re.findall(r"^\w[\w \*]*?\b(\w+)\s*\([^)]*\)\s*/\*@", text, re.M))


def g7_closure(units):
    """units: name -> (kernel.c text, [library header texts]).  A callee must be a library intrinsic (prototype + contract, no
    body), qcp_assert or a kernel prototype (contract equality with the proven kernel unit is checked by the caller)."""
    msgs = []
    kw = {"sizeof", "if", "for", "while", "return", "switch"}
    body_re = r"^\w[\w \*]*?\b(\w+)\s*\([^;{}]*\)\s*\{"
    proto_re = r"^\w[\w \*]*?\b(\w+)\s*\([^;{}]*\)\s*;"
    for name, (text, libs) in units.items():
        code = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
        code = re.sub(r"//.*", "", code)
        called = set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", code)) - kw
        defined = set(re.findall(body_re, code, re.M))
        protos = set(re.findall(proto_re, code, re.M))
        with_contract = prototypes_with_contract(text)
        lib_protos = set()
        for l in libs:
            lc = re.sub(r"/\*.*?\*/", "", l, flags=re.S)
            lib_protos |= set(re.findall(proto_re, lc, re.M)) & prototypes_with_contract(l)
            if re.search(r"\bFalse\b", l):
                msgs.append("%s: contract library contains False" % name)
            if re.findall(body_re, lc, re.M):
                msgs.append("%s: contract library defines a function body" % name)
        for c in sorted(called - defined):
            if c in lib_protos:
                continue
            if c in protos and c in with_contract and c in (NEON_FN, AVX_FN, "qcp_assert"):
                continue
            msgs.append("%s: callee %s is neither a library intrinsic nor a proven function" % (name, c))
        want = {"equiv": "equivalent", "neon": NEON_FN, "avx": AVX_FN}[name]
        if defined != {want}:
            msgs.append("%s: unexpected function bodies %s" % (name, sorted(defined)))
        if "qcp_assert" in called:
            c = re.search(r"\bqcp_assert\s*\([^)]*\)\s*(/\*@.*?\*/)", text, re.S)
            if not c or re.sub(r"\s+", " ", c.group(1)) != "/*@ Require condition != 0 && emp Ensure emp */":
                msgs.append("%s: qcp_assert contract is not `Require condition != 0 && emp Ensure emp`" % name)
    return msgs


# ---------------------------------------------------------------- G14: mutation self-test of the gate functions
def _decl_span(text, fn):
    m = re.search(r"^([A-Za-z_][\w \t\*]*?)\b(%s)\s*\(([^)]*)\)\s*(/\*@.*?\*/)" % re.escape(fn), text, re.S | re.M)
    return m


def mutate_decl(text, fn, kind):
    """one deliberate change of the declaration/contract of fn in a unit text"""
    m = _decl_span(text, fn)
    g = lambda i: (m.start(i), m.end(i), m.group(i))
    if kind == "contract_char":
        s, e, c = g(4)
        i = c.index("9223372036854775807")
        return text[:s] + c[:i + 18] + "6" + c[i + 19:] + text[e:]
    if kind == "signature":
        s, e, c = g(3)
        assert "const int8_t* input_a" in c
        return text[:s] + c.replace("const int8_t* input_a", "int8_t* input_a", 1) + text[e:]
    if kind == "param_name":
        s, e, c = g(3)
        return text[:s] + c.replace("input_b", "input_c", 1) + text[e:]
    if kind == "name":
        s, e, c = g(2)
        return text[:s] + c + "x" + text[e:]
    if kind == "return_type":
        s, e, c = g(1)
        return text[:s] + c.replace("void", "long", 1) + text[e:]
    if kind == "whitespace":
        s, e, c = g(4)
        assert " && " in c
        return text[:s] + c.replace(" && ", "  &&\n      ", 3) + text[e:]
    raise ValueError(kind)


def g14_selftest(ledger, k, libs):
    """k: unit name -> kernel.c text, libs: unit name -> [library header texts].  Every deliberate one-character change of a callee contract,
    a signature, a library file, the pinned difftest result or the cex expectation must be reported by the gate functions; a
    whitespace-only change of a contract must be accepted.  Baselines (no change) must be clean, so the checks are not vacuous."""
    bad, detected, accepted = [], 0, 0
    clos = lambda kk, ll: g7_closure({n: (kk[n], ll[n]) for n in kk})
    if callee_contract_problems(k) or clos(k, libs):
        bad.append("baseline is not clean: %s %s" % (callee_contract_problems(k), clos(k, libs)))
    # (1) callee contract / declaration of both kernels, changed on the equivalence side and on the kernel-unit side
    for fn, un in ((NEON_FN, "neon"), (AVX_FN, "avx")):
        for kind in ("contract_char", "signature", "param_name", "name", "return_type"):
            for side in ("equiv", un):
                kk = dict(k)
                kk[side] = mutate_decl(k[side], fn, kind)
                if callee_contract_problems(kk):
                    detected += 1
                else:
                    bad.append("%s %s change on the %s side not detected" % (fn, kind, side))
        kk = dict(k)
        kk["equiv"] = mutate_decl(k["equiv"], fn, "whitespace")
        if kk["equiv"] == k["equiv"] or callee_contract_problems(kk):
            bad.append("%s whitespace-only change rejected or not applied" % fn)
        else:
            accepted += 1
    # (2) call closure: unknown callee, library with a body, library with False
    for un in ("neon", "avx"):
        name = re.findall(r"\b(qcpo_\w+)\s*\(", re.sub(r"/\*.*?\*/", "", k[un], flags=re.S))[0]
        kk = dict(k)
        kk[un] = k[un].replace(name + "(", name + "_x(", 1)
        ll = dict(libs)
        for label, kk2, ll2 in (("unknown callee", kk, libs), ("library body", k, {**libs, un: [libs[un][0] + "\nint evil(int x) { return x; }\n"]}),
                                ("library False", k, {**libs, un: [libs[un][0] + "\n/*@ Require False Ensure emp */\n"]})):
            if clos(kk2, ll2):
                detected += 1
            else:
                bad.append("%s: %s not detected" % (un, label))
    # (3) library hash pin: one byte of one library file
    pinned = ledger["contract_libs_sha256"]
    first = sorted(pinned)[0]
    real = lambda rel: open(os.path.join(ROOT, rel), "rb").read()
    flip = lambda rel: (lambda b: b[:10] + bytes([b[10] ^ 1]) + b[11:])(real(rel)) if rel == first else real(rel)
    if lib_problems(pinned, real) or not lib_problems(pinned, flip):
        bad.append("library hash pin: baseline not clean or one-byte change not detected")
    else:
        detected += 1
    # (4) difftest comparison and (5) cex comparison against synthetic fresh data built from the pinned records
    import copy
    ev = ledger["difftest_evidence"]
    stored = json.load(open(os.path.join(ROOT, ev["path"])))
    fresh = copy.deepcopy(stored)
    fresh["generated_sha256"] = dict(ev.get("generated_sha256", {}))
    fresh["mismatches"] = 0
    if compare_difftest(fresh, stored, ev):
        bad.append("difftest baseline not clean: %s" % compare_difftest(fresh, stored, ev)[:2])
    else:
        fn0 = sorted(fresh["functions"])[0]
        gk = sorted(fresh["generated_sha256"])[0]
        for label, f in (("coq hash", lambda x: x["functions"][fn0].__setitem__("coq", x["functions"][fn0]["coq"] + 1)),
                         ("hardware hash", lambda x: x["functions"][fn0].__setitem__("hw", [h + 1 for h in x["functions"][fn0]["hw"]])),
                         ("ok flag", lambda x: x["functions"][fn0].__setitem__("ok", False)),
                         ("dropped function", lambda x: x["functions"].pop(fn0)),
                         ("N", lambda x: x.__setitem__("N", x["N"] - 1)),
                         ("regenerated source hash", lambda x: x["generated_sha256"].__setitem__(gk, "0" + x["generated_sha256"][gk][1:]))):
            m = copy.deepcopy(fresh)
            f(m)
            if compare_difftest(m, stored, ev):
                detected += 1
            else:
                bad.append("difftest: %s change not detected" % label)
    L = load_cexlib()
    exp = json.load(open(os.path.join(ROOT, "difftest", "cex-expected.json")))
    cex = json.load(open(os.path.join(ROOT, "difftest", "cex.json")))
    got = [{"avx2_sha256": e["avx2_sha256"], "neon_sha256": e["neon_sha256"], "dump_len": e["dump_len"], "levels_consistent": True,
            "first_diff": c["first_diff"], "retries": 0} for e, c in zip(exp, cex)]
    if cex_problems(L, got, exp, cex):
        bad.append("cex baseline not clean: %s" % cex_problems(L, got, exp, cex)[:2])
    else:
        i_diff = next(i for i, e in enumerate(exp) if e["must_differ"])
        for label, f in (("avx2 output hash", lambda g: g[i_diff].__setitem__("avx2_sha256", "0" + g[i_diff]["avx2_sha256"][1:])),
                         ("neon output hash", lambda g: g[i_diff].__setitem__("neon_sha256", "0" + g[i_diff]["neon_sha256"][1:])),
                         ("counterexample vanished", lambda g: g[i_diff].__setitem__("first_diff", None)),
                         ("one output byte", lambda g: g[i_diff]["first_diff"].__setitem__("avx2", g[i_diff]["first_diff"]["avx2"] + 1)),
                         ("difference inside the image", lambda g: g[0].__setitem__("first_diff", {"offset_in_dump": 0, "avx2": 0, "neon": 1, "in_group1": True, "pair_a_b": [0, 0]}))):
            g2 = copy.deepcopy(got)
            f(g2)
            if cex_problems(L, g2, exp, cex):
                detected += 1
            else:
                bad.append("cex: %s change not detected" % label)
    gate("G14 gate-selftest", "FAIL" if bad else "PASS", "; ".join(bad[:6]) if bad else
         "%d one-character/one-field mutations detected, %d whitespace-only changes accepted, baselines clean" % (detected, accepted))


# ---------------------------------------------------------------- qcp + VC proofs
class Unit:
    def __init__(self, name, work, stem, ns, strat, lanes, manual, chunks, logic, gen_unit, gen_args):
        self.name, self.stem, self.ns, self.strat, self.lanes, self.manual, self.chunks = name, stem, ns, strat, lanes, manual, chunks
        self.dir = os.path.join(work, "u-" + name)
        self.logic = logic
        self.gen_unit, self.gen_args = gen_unit, gen_args
        self.rc = None
        self.msg = ""


def qcp_run(u, timeout):
    os.makedirs(os.path.join(u.dir, "out"), exist_ok=True)
    t = time.time()
    cmd = ["timeout", str(timeout), "prlimit", "--as=%d" % MEM_QCP, ENV, "qcp", "--arch=64", "--endian=little", "--no-float-finite-vc",
           "--input-file=" + os.path.join(u.dir, "kernel.c"), "--coq-output-dir=" + os.path.join(u.dir, "out"),
           "--coq-logic-path=" + u.ns, "-slp", u.dir, u.strat]
    p = subprocess.Popen(cmd, cwd=u.dir, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    n = 0
    with open(os.path.join(u.dir, "prog.log"), "w") as fh:
        for line in p.stdout:
            if line.startswith("### Stmt"):
                n += 1
                fh.write("[%7.0fs #%d] %s\n" % (time.time() - t, n, re.sub(r"\(/srv[^)]*\)", "", line.strip())[:160]))
            elif re.search(r"rror|ail|annot|xception|abort|Fatal|fatal|not found|Unrecognized", line) and "Strategy" not in line[:40]:
                fh.write("[%7.0fs] %s\n" % (time.time() - t, line.strip()[:300]))
            fh.flush()
    p.wait()
    u.rc = p.returncode
    u.qcp_seconds = int(time.time() - t)
    with open(os.path.join(u.dir, "rc.txt"), "w") as fh:
        fh.write("rc=%d seconds=%d\n" % (u.rc, u.qcp_seconds))
    return u.rc == 0 and os.path.exists(os.path.join(u.dir, "out", "kernel_goal.v"))


def strategy_dir(work, key, ns, strat_file, hfile, proof_file):
    d = os.path.join(work, "strat-" + key)
    os.makedirs(d)
    shutil.copy(strat_file, d)
    shutil.copy(hfile, d)
    rc, out = run([ENV, "StrategyCheck", "--arch=64", "--endian=little", "--no-exec-info", "--input-file=" + os.path.join(d, os.path.basename(strat_file)),
                   "--coq-output-dir=" + d, "--coq-logic-path=" + ns], 600, cwd=d, log=os.path.join(d, "strategycheck.log"))
    if rc:
        return None
    shutil.copy(proof_file, os.path.join(d, ns + "_strategy_proof.v"))
    return d


def coqc(fl, libs, f, cwd, timeout=7200):
    return run([ENV, "coqc"] + fl + libs + [f], timeout, cwd=cwd, mem=MEM_COQ)


def prove_unit(u, lib, obs, strat, ldir, args, allow, work):
    """strat compile + goal compile + generated per-VC proofs + Final.v; returns (ok, message)."""
    fl = coq_flags()
    libs = ["-R", lib, "", "-R", strat, u.strat, "-R", obs, "VektoSpec", "-R", os.path.join(u.dir, "out"), u.ns, "-R", os.path.join(u.dir, "final"), u.ns]
    goal = os.path.join(u.dir, "out", "kernel_goal.v")
    os.makedirs(os.path.join(u.dir, "final"), exist_ok=True)
    t = time.time()
    rc, out = coqc(fl, libs, "kernel_goal.v", os.path.join(u.dir, "out"))
    open(os.path.join(u.dir, "goal-compile.log"), "w").write(out + "\nrc=%d\n" % rc)
    if rc:
        return False, "kernel_goal.v does not compile: " + out[:300]
    rc, out = run(["python3", os.path.join(HERE, "gen", "gen_proofs.py"), goal, u.stem, u.ns, u.strat, u.lanes, os.path.join(u.dir, "final"),
                   str(u.chunks), os.path.join(HERE, "gen", u.manual)], 600, log=os.path.join(u.dir, "gen.log"))
    if rc:
        return False, "gen_proofs failed: " + out[:300]
    fdir = os.path.join(u.dir, "final")
    chunk_files = sorted(f for f in os.listdir(fdir) if re.match(r"c\d+\.v$", f))
    bad = []
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        def one(f):
            rc, out = coqc(fl, libs, f, fdir)
            open(os.path.join(fdir, f[:-2] + ".log"), "w").write(out + "\nrc=%d\n" % rc)
            return f, rc
        for f, rc in ex.map(one, chunk_files):
            if rc:
                bad.append(f)
    if bad:
        return False, "proof chunks failed: %s" % bad
    rc, out = coqc(fl, libs, "Final.v", fdir)
    open(os.path.join(fdir, "Final.log"), "w").write(out + "\nrc=%d\n" % rc)
    if rc:
        return False, "Final.v failed: " + out[-300:]
    nvc = len(re.findall(r"^Axiom proof_of_%s_\S+ :" % re.escape(u.stem), open(goal).read(), re.M))
    ok, blocks, extra = check_assumptions(out, allow, nvc)
    if not ok:
        return False, "assumptions: %d blocks for %d VCs, extra %s" % (blocks, nvc, extra)
    forbidden = []
    for f in chunk_files:
        tx = re.sub(r"\(\*.*?\*\)", "", open(os.path.join(fdir, f)).read(), flags=re.S)
        forbidden += re.findall(r"\b(Admitted|Axiom|Parameter|admit|Abort)\b", tx)
    if forbidden:
        return False, "forbidden words in generated proofs: %s" % sorted(set(forbidden))
    return True, "%d VCs proved (Qed), assumptions whitelisted, %.0fs" % (nvc, time.time() - t)


STAGES = ["static", "difftest", "cex", "lane", "closure", "selftest", "neon", "avx", "equiv"]
STATE = {"unit_qcp_seconds": {}, "workdir": None, "t0": None, "args": None, "partial": False, "partial_reason": []}


def parse_only(text):
    """--only stage,stage,...: development aid; the run is PARTIAL.  Dependencies are added (units need lane, closure, static)."""
    sel = set(x.strip() for x in text.split(",") if x.strip())
    bad = sorted(sel - set(STAGES))
    if bad:
        raise SystemExit("unknown stage(s) %s; stages: %s" % (bad, ", ".join(STAGES)))
    if sel & {"neon", "avx", "equiv"}:
        sel |= {"lane", "closure"}
    if "selftest" in sel:
        sel.add("closure")
    if "closure" in sel:
        sel.add("static")
    return sel


def write_status(final):
    r = STATE
    missing = [g for g in EXPECTED_GATES if g not in results]
    failing = [g for g, (s, _) in sorted(results.items()) if s != "PASS"]
    complete = final and not r["partial"] and not missing and not failing
    if complete:
        rc = 0
    elif failing or (final and not r["partial"]):
        rc = 3
    elif final:
        rc = 4
    else:
        rc = None
    a = r["args"]
    st = {"command_line": " ".join(shlex.quote(x) for x in [sys.executable] + sys.argv), "argv": sys.argv, "cwd": os.getcwd(),
          "python": sys.version.split()[0], "host": platform.node(), "workdir": r["workdir"], "jobs": a.jobs, "qcp_timeout": a.qcp_timeout,
          "only": a.only, "stop_before_qcp": a.stop_before_qcp, "partial": r["partial"], "partial_reason": r["partial_reason"],
          "started": time.strftime("%Y-%m-%d %H:%M:%S %Z", time.localtime(r["t0"])), "seconds": int(time.time() - r["t0"]),
          "finished": final, "gates": {g: {"status": s, "message": m} for g, (s, m) in sorted(results.items())},
          "expected_gates": EXPECTED_GATES, "missing_gates": missing, "failing_gates": failing,
          "unit_qcp_seconds": r["unit_qcp_seconds"], "ledger_sha256": sha(os.path.join(ROOT, "ledger.json")),
          "check_py_sha256": sha(os.path.abspath(__file__)), "passed": bool(complete), "rc": rc}
    with open(os.path.join(r["workdir"], "status.json"), "w") as fh:
        json.dump(st, fh, indent=1, ensure_ascii=False)
    return rc


def guarded(name, fn, *a):
    """runs a gate function; an exception is a FAIL of that gate, never a silent pass"""
    try:
        fn(*a)
    except BaseException as e:  # noqa
        import traceback
        gate(name, "FAIL", "exception: %s" % traceback.format_exc()[-400:])


def pipeline(args, only, ledger, work, allow):
    want = lambda s: only is None or s in only
    g2_ok = True
    side = []
    if want("static"):
        g1(ledger)
        g2_ok = g2(ledger, work)
        g3(ledger)
        g6(ledger)
    if want("difftest"):
        side.append(threading.Thread(target=guarded, args=("G12 difftest-rerun", g12_difftest, args, ledger, work)))
    if want("cex"):
        side.append(threading.Thread(target=guarded, args=("G13 cex-original", g13_cex, ledger, work)))
    for t in side:
        t.start()
    try:
        _pipeline_units(args, only, ledger, work, allow, want, g2_ok)
    finally:
        for t in side:
            t.join()


def _pipeline_units(args, only, ledger, work, allow, want, g2_ok):
    lib = None
    if want("lane"):
        lib = lane_layer(args, ledger, work, allow)
    need_units = want("closure") or want("selftest") or any(want(n) for n in ("neon", "avx", "equiv"))
    if not need_units:
        return
    if not g2_ok or (want("lane") and lib is None):
        for g in ("G7 closure", "G8 qcp", "G9 vc-proofs", "G10 b1-scan", "G14 gate-selftest"):
            gate(g, "BLOCKED", "lowering or lane layer failed")
        return
    obs = os.path.join(work, "obs")

    # unit sources from the tool output
    gen_neon, gen_avx, gen_eq = (os.path.join(HERE, "gen", n) for n in ("mk_neon_unit.py", "mk_avx_unit.py", "mk_equiv_unit.py"))
    pp = os.path.join(work, "pp")
    units = [
        Unit("neon", work, NEON_FN, "VaddNeon", "vadd_neon_arrays", "NeonUd", "manual_neon.py", 16, "VaddNeon", gen_neon, [pp + "/neon/out/unit-neon.normalized.c"]),
        Unit("avx", work, AVX_FN, "VaddAvx", "vadd_avx_arrays", "AvxVc", "manual_avx.py", 32, "VaddAvx", gen_avx, [pp + "/x86/out/unit-avx.normalized.c"]),
        Unit("equiv", work, "equivalent", "VaddEquiv", "vadd_avx_arrays", "EquivVc", "manual_equiv.py", 8, "VaddEquiv", gen_eq, [os.path.join(ROOT, "spec.c")]),
    ]
    for u in units:
        os.makedirs(u.dir)
        rc, out = run(["python3", u.gen_unit] + u.gen_args + [u.dir], 600, log=os.path.join(u.dir, "gen-unit.log"))
        if rc:
            gate("G7 closure", "FAIL", "unit generation %s failed: %s" % (u.name, out[:300]))
            return
    # call closure
    rd = lambda p: open(p).read()
    k = {u.name: rd(os.path.join(u.dir, "kernel.c")) for u in units}
    libtxt = {"neon": [rd(os.path.join(units[0].dir, "qcpo_neon.h"))], "avx": [rd(os.path.join(units[1].dir, "qcpo_avx.h"))], "equiv": []}
    msgs = g7_closure({n: (k[n], libtxt[n]) for n in k})
    msgs += callee_contract_problems(k)
    for un, hdr in (("neon", "qcpo_neon.h"), ("avx", "qcpo_avx.h")):
        if sha(os.path.join(ROOT, "contracts", un, hdr)) != sha(os.path.join(next(x for x in units if x.name == un).dir, hdr)):
            msgs.append("generated %s differs from contracts/%s/%s" % (hdr, un, hdr))
    gate("G7 closure", "FAIL" if msgs else "PASS", "; ".join(msgs) if msgs else
         "all callees are library intrinsics (prototype + contract, no body), qcp_assert, or kernels proven in their own units; declaration and contract of every called kernel equal (whitespace-normalised) to the proven unit's")
    if want("selftest"):
        guarded("G14 gate-selftest", g14_selftest, ledger, k, libtxt)
    if msgs:
        return
    if lib is None:
        return

    # strategies (shared by avx and equiv)
    sd = {}
    sd["neon"] = strategy_dir(work, "neon", "vadd_neon_arrays", os.path.join(ROOT, "contracts/neon/vadd_neon_arrays.strategies"),
                              os.path.join(ROOT, "contracts/neon/vadd_array_def.h"), os.path.join(ROOT, "contracts/neon/vadd_neon_arrays_strategy_proof.v"))
    sd["avx"] = strategy_dir(work, "avx", "vadd_avx_arrays", os.path.join(ROOT, "contracts/avx/vadd_avx_arrays.strategies"),
                             os.path.join(ROOT, "contracts/avx/vadd_array_def.h"), os.path.join(ROOT, "contracts/avx/vadd_avx_arrays_strategy_proof.v"))
    if not all(sd.values()):
        gate("G8 qcp", "FAIL", "StrategyCheck failed")
        return
    fl = coq_flags()
    for key, ns in (("neon", "vadd_neon_arrays"), ("avx", "vadd_avx_arrays")):
        for f in (ns + "_strategy_goal.v", ns + "_strategy_proof.v"):
            rc, out = coqc(fl, ["-R", lib, "", "-R", sd[key], ns], f, sd[key], 3600)
            if rc:
                gate("G9 vc-proofs", "FAIL", "strategy file %s: %s" % (f, out[:300]))
                return
    strat_of = {"neon": sd["neon"], "avx": sd["avx"], "equiv": sd["avx"]}

    if args.stop_before_qcp:
        return
    # qcp runs in parallel (the NEON whole-kernel run is the longest)
    units = [u for u in units if want(u.name)]
    if not units:
        return
    qres, scan, pres = {}, {}, {}

    def job(u):
        qres[u.name] = qcp_run(u, args.qcp_timeout)
        STATE["unit_qcp_seconds"][u.name] = u.qcp_seconds
        print("qcp %s rc=%s %ds" % (u.name, u.rc, u.qcp_seconds), flush=True)
        if not qres[u.name]:
            return
        rc, out = run(["python3", SCAN, os.path.join(u.dir, "out", "kernel_goal.v")], 1800, log=os.path.join(u.dir, "b1-scan.log"))
        tot = [l for l in out.splitlines() if l.startswith("TOTAL")]
        scan[u.name] = (bool(tot) and " 0 VCs with duplicate-address LHS" in tot[0], tot[0] if tot else out[-200:])
        pres[u.name] = prove_unit(u, lib, obs, strat_of[u.name], None, args, allow, work)
        print("prove %s: %s %s" % (u.name, "OK" if pres[u.name][0] else "FAIL", pres[u.name][1]), flush=True)

    th = [threading.Thread(target=job, args=(u,)) for u in units]
    for t in th:
        t.start()
    for t in th:
        t.join()
    bad = [u.name for u in units if not qres.get(u.name)]
    gate("G8 qcp", "FAIL" if bad else "PASS", ("qcp failed: %s" % bad) if bad else
         ", ".join("%s %ds" % (u.name, u.qcp_seconds) for u in units))
    if bad:
        return
    gate("G10 b1-scan", "PASS" if all(v[0] for v in scan.values()) else "FAIL", "; ".join("%s: %s" % (n, v[1]) for n, v in sorted(scan.items())))
    msgs = ["%s: %s" % (n, v[1]) for n, v in sorted(pres.items()) if not v[0]]
    gate("G9 vc-proofs", "FAIL" if msgs else "PASS", "; ".join(msgs) if msgs else "; ".join("%s: %s" % (n, v[1]) for n, v in sorted(pres.items())))


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--jobs", type=int, default=32)
    ap.add_argument("--workdir", default=None)
    ap.add_argument("--qcp-timeout", type=int, default=14400)
    ap.add_argument("--stop-before-qcp", action="store_true", help="development aid (PARTIAL run): stop after the strategy compile")
    ap.add_argument("--only", default=None, help="development aid (PARTIAL run): comma-separated stages from %s" % ",".join(STAGES))
    args = ap.parse_args()
    ledger = json.load(open(os.path.join(ROOT, "ledger.json")))
    work = os.path.abspath(args.workdir or tempfile.mkdtemp(prefix="w25check-"))
    if os.path.exists(work) and os.listdir(work):
        print("workdir must be empty:", work)
        return 2
    only = parse_only(args.only) if args.only else None
    os.makedirs(work, exist_ok=True)
    print("workdir", work, flush=True)
    STATE.update(workdir=work, t0=time.time(), args=args, partial=bool(only) or args.stop_before_qcp,
                 partial_reason=(["--only " + args.only] if only else []) + (["--stop-before-qcp"] if args.stop_before_qcp else []))
    write_status(False)
    allow = allowlist()
    if sha(os.path.join(HERE, "assumptions-allowlist.STANDARD.txt")) != ledger["assumption_allowlist_sha256"]:
        gate("G4 allowlist", "FAIL", "allowlist sha256 differs from ledger")
    else:
        try:
            pipeline(args, only, ledger, work, allow)
        except BaseException:  # noqa
            import traceback
            gate("pipeline", "FAIL", "exception: " + traceback.format_exc()[-600:])
    print("total seconds %d" % (time.time() - STATE["t0"]))
    return summary()


def summary():
    rc = write_status(True)
    st = json.load(open(os.path.join(STATE["workdir"], "status.json")))
    print("\nSUMMARY:", json.dumps({k: v[0] for k, v in sorted(results.items())}))
    if st["failing_gates"]:
        print("NOT COMPLETE: gates not passing: %s" % st["failing_gates"])
    elif st["partial"]:
        print("PARTIAL RUN (%s): gates run all pass, but this is NOT a complete check; missing gates: %s; passed=false, rc=4" % (
            ", ".join(st["partial_reason"]), st["missing_gates"]))
    elif st["missing_gates"]:
        print("NOT COMPLETE: missing gates %s" % st["missing_gates"])
    else:
        print("ALL GATES PASS")
    print("status.json:", os.path.join(STATE["workdir"], "status.json"), "passed=%s rc=%s" % (st["passed"], rc))
    return rc


if __name__ == "__main__":
    sys.exit(main())
