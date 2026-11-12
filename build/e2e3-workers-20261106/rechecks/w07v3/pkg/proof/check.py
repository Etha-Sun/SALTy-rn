#!/usr/bin/env python3
"""qs8-vprelu (AVX2 -> RVV) package check: the only final entry.
usage: python3 proof/check.py --run-dir <empty or non-existent directory> [--jobs N] [--only stage[,stage...]]
Run from any directory; everything is generated under --run-dir (must be empty or absent; nothing is written inside the package).
Exit 0 only if every stage passes in a complete (no --only) run.  A run with --only is partial: status.json says so and rc is 2.
There is deliberately no --update* option.  <run-dir>/status.json records the full command line, the stage results and `passed`.

Stages (in order):
  identity      sha256 of impl/ and target/, contract libraries, allowlist (against ledger.json)
  lowering      rvv_ptr_lower on the RVV target; token-equality of the annotated unit with the tool output
  coq_core      PreluCore / PreluSpec / PreluChain / lane libraries / observation compile; Print Assumptions of prelu_core_x86_rvv
  difftest      every named lane function against the real instruction (RVV: qemu VLEN 128/256/512; x86: gcc -mavx2)
  rvv_vc        per VLEN: QCP on the annotated RVV unit, Coq proof of every verification condition, Print Assumptions vs allowlist
  closure       every function called by a proved kernel is a proved function or a contract-library intrinsic; the tool's wrapper
                definitions (header bodies) are mechanically checked to be plain forwarders `*(r) = INTRIN(args in order)`
  avx2_vc       QCP proof of the AVX2 kernel                                   (QCP whole kernel, 380 VCs in 32 parallel Parts + module ascription)
  bridge        spec.c + bridge.c: QCP proof of `equivalent`, comparator body
  witness       non-emptiness of the Require of spec.c::equivalent
  contract_eq   the contract (signature + Require/Ensure) with which each kernel is proved equals, token for token (whitespace only
                normalised), the contract spec/bridge calls it with; the proved AVX2 program equals the tool output up to comments
"""
import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENV = "/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh"
TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tool", "rvv_ptr_lower", "rvv_ptr_lower.py")
ZZ = "/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools"
VLENS = (128, 256, 512)
RUN = None  # set by main(): --run-dir
JOBS = 32   # --jobs
QS = []     # Coq -Q map, set by main()


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def P(*a):
    return os.path.join(PKG, *a)


def sh(cmd, log, cwd=None, timeout=None):
    """Run a command under env-exec.sh; append output to <log>; return rc."""
    os.makedirs(os.path.dirname(log), exist_ok=True)
    with open(log, "a") as f:
        f.write("$ %s\n" % " ".join(cmd))
        f.flush()
        return subprocess.call([ENV] + cmd, stdout=f, stderr=subprocess.STDOUT, cwd=cwd or PKG, timeout=timeout)


def coqc(src, qs, log, limit=None):
    """limit: (timeout seconds, address-space bytes); enforced by coreutils `timeout`/`prlimit` so coqc itself is killed."""
    flags = json.load(open(os.environ["QCP_COQ_FLAGS"]))["flags"]
    i = flags.index("coqc") + 1
    cmd = flags[:i] + [a for q in qs for a in ("-Q", q[0], q[1])] + flags[i:] + [src]
    if limit:
        cmd = ["timeout", str(limit[0]), "prlimit", "--as=%d" % limit[1]] + cmd
    with open(log, "a") as f:
        f.write("$ %s\n" % " ".join(cmd))
        f.flush()
        return subprocess.call(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=PKG)


def allowlist():
    out = []
    for l in open(P("proof", "assumptions-allowlist.txt")):
        l = l.split("#")[0].strip()
        if l:
            out.append(l)
    return out


def assumptions_ok(text, allow):
    """text: coqc output containing Print Assumptions results. Returns (ok, unexpected axiom names)."""
    bad = set()
    for l in text.splitlines():
        m = re.match(r"^(\S+)\s*:\s", l)
        if m and not l.startswith(("Axioms:", "Closed")):
            n = m.group(1)
            if not any(a == n or a.endswith("." + n) or n.endswith("." + a) for a in allow):
                bad.add(n)
    return not bad, sorted(bad)


# ---------------------------------------------------------------- stages
def stage_identity(led, res):
    ok = True
    for k, v in led["sources"].items():
        h = sha(P(k))
        res.setdefault("hashes", {})[k] = h
        if h != v["sha256"]:
            print("identity: sha256 mismatch", k, h, v["sha256"])
            ok = False
    for isa, lib in led["intrinsic_contract_libraries"].items():
        if not isinstance(lib, dict):
            continue
        for f in lib["files"]:
            if sha(P(f["path"])) != f["sha256"]:
                print("identity: contract library changed", f["path"])
                ok = False
    for grp, files in (("bridge", led.get("bridge", {}).get("files", [])), ("avx2", led.get("avx2", {}).get("files", [])),
                       ("tool", led["tool"]["snapshot_files"])):
        for f in files:
            if sha(P(f["path"])) != f["sha256"]:
                print("identity: %s file changed" % grp, f["path"])
                ok = False
    if sha(TOOL) != led["tool"]["sha256"]:
        print("identity: tool snapshot changed")
        ok = False
    # gate rule 5: the in-package tool must be the repository-approved version, pinned by sha256 in the ledger
    if sha(TOOL) != led["tool"]["approved_sha256"] or led["tool"]["sha256"] != led["tool"]["approved_sha256"]:
        print("identity: tool is not the approved version", sha(TOOL), led["tool"]["approved_sha256"])
        ok = False
    for f in led.get("wrapper_exec", {}).get("files", []):
        if sha(P(f["path"])) != f["sha256"]:
            print("identity: wrapper_exec file changed", f["path"])
            ok = False
    return ok


def stage_lowering(led, res):
    out = os.path.join(RUN, "lowered", "rvv")
    os.makedirs(out, exist_ok=True)
    rc = sh([sys.executable, TOOL, "--isa", "rvv", "--out-dir", out, P("target", "qs8-vprelu-rvv-u1v.c")], os.path.join(RUN, "logs", "lowering.log"))
    if rc != 0:
        return False
    sys.path.insert(0, P("proof", "gen"))
    from annotate import tokens
    low = open(os.path.join(out, "qs8-vprelu-rvv-u1v.lowered.c")).read()
    j = low.rfind("\nvoid", 0, low.index("xnn_qs8_vprelu_ukernel__rvv_u1v")) + 1
    ann = open(P("proof", "units", "rvv", "kernel.c.in")).read()
    same = tokens(low[j:]) == tokens(ann)
    ref = open(P("proof", "lowered", "rvv", "qs8-vprelu-rvv-u1v.lowered.c")).read()
    refd_r = P("proof", "lowered", "rvv")
    res["rvv_lowered_equals_committed"] = (low == ref) and sorted(os.listdir(out)) == sorted(os.listdir(refd_r)) and all(
        open(os.path.join(out, f), "rb").read() == open(os.path.join(refd_r, f), "rb").read() for f in os.listdir(out))
    if not res["rvv_lowered_equals_committed"]:
        print("lowering: rvv tool output differs from proof/lowered/rvv")
    res["tool_sha256"] = sha(TOOL)
    if not same:
        print("lowering: annotated unit differs from tool output (more than comments)")
    ox = os.path.join(RUN, "lowered", "x86")
    os.makedirs(ox, exist_ok=True)
    rc = sh([sys.executable, TOOL, "--isa", "x86", "--out-dir", ox, P("impl", "qs8-vprelu-avx2-u16.c")], os.path.join(RUN, "logs", "lowering.log"))
    if rc != 0:
        return False
    refd = P("proof", "lowered", "x86")
    same_x = sorted(os.listdir(ox)) == sorted(os.listdir(refd)) and all(open(os.path.join(ox, f), "rb").read() == open(os.path.join(refd, f), "rb").read() for f in os.listdir(ox))
    res["x86_lowered_equals_committed"] = same_x
    if not same_x:
        print("lowering: x86 tool output differs from proof/lowered/x86")
    j = json.load(open(os.path.join(ox, "qs8-vprelu-avx2-u16.lowering.json")))
    if j["tool"] != "rvv_ptr_lower " + led["tool"]["version"] or j["input_sha256"] != led["sources"]["impl/qs8-vprelu-avx2-u16.c"]["sha256"]:
        print("lowering: x86 tool version/input hash differs from ledger", j["tool"], j["input_sha256"])
        return False
    return same and same_x and res["rvv_lowered_equals_committed"]


CORE = [("contracts/common/FpCompute.v", "FpCompute", "FpCompute"),
        ("proof/bridge/PreluCore.v", "PreluSpec", "PreluSpec"),
        ("proof/bridge/PreluSpec.v", "PreluSpec", "PreluSpec"),
        ("contracts/rvv/RvvLanes.v", "RvvContracts", "RvvContracts"),
        ("proof/bridge/PreluChain.v", "PreluSpec", "PreluSpec"),
        ("proof/bridge/PreluVC.v", "PreluSpec", "PreluSpec"),
        ("contracts/x86/X86Lanes.v", "X86Contracts", "X86Contracts"),
        ("contracts/x86/X86Lists.v", "X86Contracts", "X86Contracts"),
        ("proof/bridge/AvxChar.v", "PreluSpec", "PreluSpec"),
        ("proof/bridge/PreluX86.v", "PreluSpec", "PreluSpec"),
        ("proof/bridge/AvxVC.v", "PreluSpec", "PreluSpec"),
        ("proof/bridge/AvxMath.v", "PreluSpec", "PreluSpec"),
        ("spec/observation.v", "VektoSpec", "VektoSpec")]
QS_DIRS = ("FpCompute", "PreluSpec", "RvvContracts", "X86Contracts", "VektoSpec", "PreluRvv")


def stage_coq_core(led, res):
    for d in QS_DIRS:
        os.makedirs(os.path.join(RUN, "build", d), exist_ok=True)
    log = os.path.join(RUN, "logs", "coq_core.log")
    for src, d, _ in CORE:
        dst = os.path.join(RUN, "build", d, os.path.basename(src))
        shutil.copy(P(src), dst)
        if coqc(os.path.abspath(dst), [(os.path.abspath(q), n) for q, n in QS], log) != 0:
            print("coq_core: failed", src)
            return False
    # strategies: regenerate the goal with StrategyCheck, then compile goal + hand proof
    qcp_dir = os.path.dirname(os.path.realpath(subprocess.check_output([ENV, "which", "qcp"], text=True).strip()))
    sc = os.path.join(qcp_dir, "StrategyCheck")
    for n in ("mod1", "prelu_char"):
        o = os.path.join(RUN, "build", "PreluRvv")
        if sh([sc, "--arch=64", "--endian=little", "--no-exec-info", "--input-file=" + P("proof", "c", "PreluRvv", n + ".strategies"),
               "--coq-output-dir=" + o, "--coq-logic-path=PreluRvv"], log) != 0:
            return False
        shutil.copy(P("proof", "coq", "PreluRvv", n + "_strategy_proof.v"), o)
        for f in (n + "_strategy_goal.v", n + "_strategy_proof.v"):
            if coqc(os.path.abspath(os.path.join(o, f)), [(os.path.abspath(q), nn) for q, nn in QS], log) != 0:
                print("coq_core: strategy failed", f)
                return False
    # Print Assumptions of the element-level equivalence theorem
    t = os.path.join(RUN, "build", "PreluSpec", "AssumCore.v")
    open(t, "w").write("From PreluSpec Require Import PreluCore.\nPrint Assumptions prelu_core_x86_rvv.\n")
    out = os.path.join(RUN, "logs", "assum_core.log")
    open(out, "w").close()
    if coqc(os.path.abspath(t), [(os.path.abspath(q), n) for q, n in QS], out) != 0:
        return False
    ok, bad = assumptions_ok(open(out).read(), allowlist())
    res["core_assumptions_unexpected"] = bad
    return ok


def stage_difftest(led, res):
    qs = [(os.path.abspath(q), n) for q, n in QS]
    ev = os.path.join(RUN, "build")
    summ = {}
    for isa in ("rvv", "x86"):
        cs = os.path.join(RUN, "dt_coqeval_%s.sh" % isa)
        qargs = " ".join("-Q %s %s" % (os.path.join(PKG, q), n) for q, n in qs)
        open(cs, "w").write("#!/usr/bin/env bash\ncd %s\nexec python3 %s %s \"$1\"\n" % (PKG, P("difftest", "coqc_wrap.py"), qargs))
        out = os.path.join(RUN, "difftest", isa)
        extra = ["--cases", str(led["difftest"][isa + "_cases"])]
        rc = sh([sys.executable, P("difftest", isa, "run.py"), "--out", out, "--coqc", cs] + extra, os.path.join(RUN, "logs", "difftest_%s.log" % isa))
        if rc != 0:
            print("difftest", isa, "failed rc", rc)
            return False
        j = json.load(open(os.path.join(out, "%s-difftest.json" % isa)))
        funcs = j.get("per_function") or j["functions"]
        summ[isa] = {"total_failures": j["total_failures"], "functions": funcs}
        if j["total_failures"] != 0 or any(v["failures"] or not v["cases"] for v in funcs.values()):
            return False
        want = set(led["difftest"][isa + "_functions"])
        if want != set(funcs):
            print("difftest", isa, "function set differs from ledger", sorted(want ^ set(funcs)))
            return False
    res["difftest"] = summ
    # gate rule 6: helpers with C bodies (the tool's pointer-form wrappers, qcp_p_copy_*) are executed, not only modelled:
    # the tool-lowered kernels compiled with the tool's wrapper header run against the original kernels.
    low = os.path.join(RUN, "lowered")
    if not os.path.isdir(os.path.join(low, "x86")) or not os.path.isdir(os.path.join(low, "rvv")):
        print("difftest: wrapper_exec needs the lowering stage output", low)
        return False
    wout = os.path.join(RUN, "difftest", "wrapper_exec")
    wrc = sh([sys.executable, P("difftest", "wrapper_exec", "run.py"), "--pkg", PKG, "--lowered", low, "--out", wout,
              "--cases", str(led["wrapper_exec"]["cases"])], os.path.join(RUN, "logs", "wrapper_exec.log"))
    if wrc != 0:
        print("difftest: wrapper_exec failed rc", wrc)
        return False
    wj = json.load(open(os.path.join(wout, "wrapper-exec.json")))
    res["wrapper_exec"] = wj
    return bool(wj["ok"])


def stage_rvv_vc(led, res):
    allow = allowlist()
    jobs = {}
    with cf.ThreadPoolExecutor(max_workers=3) as ex:
        for V in VLENS:
            jobs[V] = ex.submit(rvv_one, V, allow)
    ok = True
    for V, j in jobs.items():
        r = j.result()
        res.setdefault("rvv_vc", {})[str(V)] = r
        ok = ok and r["ok"]
    return ok


def rvv_one(V, allow):
    d = os.path.join(RUN, "rvv%d" % V)
    os.makedirs(os.path.join(d, "o"), exist_ok=True)
    log = os.path.join(RUN, "logs", "rvv%d.log" % V)
    L = V // 8
    sub = lambda s: s.replace("@L@", str(L)).replace("@V@", str(V))
    unit = "".join(sub(open(P("proof", "units", "rvv", f)).read() + "\n") for f in ("frontend.h.in",)) + \
        sub(open(P("contracts", "rvv", "rvv_contracts.h.in")).read()) + "\n" + sub(open(P("proof", "units", "rvv", "kernel.c.in")).read())
    open(os.path.join(d, "unit.c"), "w").write(unit)
    ns = "PreluRvv%d" % V
    if subprocess.call(["gcc", "-E", "-P", "-CC", "-nostdinc", os.path.join(d, "unit.c"), "-o", os.path.join(d, "o", "flat.c")]) != 0:
        return {"ok": False, "why": "gcc -E"}
    rc = sh(["qcp", "--arch=64", "--endian=little", "--no-float-finite-vc", "--no-exec-info", "--input-file=" + os.path.join(d, "o", "flat.c"),
             "--coq-output-dir=" + os.path.join(d, "o"), "--coq-logic-path=" + ns, "-slp", P("proof", "c", "PreluRvv"), "PreluRvv"], log)
    if rc != 0:
        return {"ok": False, "why": "qcp rc=%d" % rc}
    qs = [(os.path.abspath(q), n) for q, n in QS] + [(os.path.abspath(d), ns)]
    open(os.path.join(d, "Model.v"), "w").write(sub(open(P("proof", "coq", "PreluRvv", "Model.v.in")).read()))
    shutil.copy(os.path.join(d, "o", "flat_goal.v"), os.path.join(d, "flat_goal.v"))
    # the generated goal imports <ns>.Model
    g = open(os.path.join(d, "flat_goal.v")).read()
    for f in ("Model.v", "flat_goal.v"):
        if coqc(os.path.abspath(os.path.join(d, f)), qs, log) != 0:
            return {"ok": False, "why": "coqc " + f}
    body = os.path.join(d, "body.v")
    if subprocess.call([sys.executable, P("proof", "gen", "gen_body.py"), os.path.join(d, "flat_goal.v"), P("proof", "coq", "PreluRvv", "hand.v.in"),
                        P("proof", "coq", "PreluRvv", "body_prefix.v"), str(V), body]) != 0:
        return {"ok": False, "why": "gen_body"}
    names = open(body + ".names").read().split()
    chk = os.path.join(d, "Checked.v")
    open(chk, "w").write(open(P("proof", "coq", "PreluRvv", "header.v.in")).read().replace("PreluRvv128", ns) + open(body).read() + "\nEnd Checked_flat.\n"
                         + "".join("Print Assumptions Checked_flat.proof_of_xnn_qs8_vprelu_ukernel__rvv_u1v_%s.\n" % n for n in names))
    if re.search(r"\b(Admitted|Admit|Axiom|Parameter)\b", open(chk).read()):
        return {"ok": False, "why": "Admitted/Axiom/Parameter in Checked.v"}
    out = os.path.join(RUN, "logs", "rvv%d.checked.log" % V)
    open(out, "w").close()
    if coqc(os.path.abspath(chk), qs, out) != 0:
        return {"ok": False, "why": "coqc Checked.v (log %s)" % out}
    ok, bad = assumptions_ok(open(out).read(), allow)
    return {"ok": ok, "vcs": len(names), "unexpected_axioms": bad}


def wrapper_forms(path, kind, called):
    """Mechanical check (gate rule 6 / user plan (b)): every wrapper the lowered kernel calls is, in the tool's header, a plain forwarder:
    `*(r) = INTRIN(*(a0), (a1), ...)` / `INTRIN(...)` over exactly its parameters, each once, in order; no constants, casts, swaps or
    other statements.  The intrinsic is the wrapper's name without the tool prefix; qcp_copy_*/qcp_p_copy_* are plain struct copies.
    Returns (ok, number of wrappers checked)."""
    t = open(path).read()
    pre = "qcpo_" if kind == "x86" else "qcp_p_"
    intr_pre = "" if kind == "x86" else "__riscv_"
    seen, bad = set(), []
    for m in re.finditer(r"^#define ((?:qcpo_|qcp_p_|qcp_copy_)\w*)\(([^)]*)\) (.*)$", t, re.M):
        name, params, body = m.group(1), [x.strip() for x in m.group(2).split(",")], m.group(3).strip()
        if body.startswith("(QCP_XC_DISTINCT("):
            body = body[body.index(")), ") + 4:-1]
        elif body.startswith("(((void)0), "):
            body = body[len("(((void)0), "):-1]
        elif body.startswith("(") and body.endswith(")"):
            body = body[1:-1]
        else:
            bad.append((name, "body shape"))
            continue
        c = re.fullmatch(r"\*\((\w+)\) = \*\((\w+)\)", body)
        if c:
            if name.startswith("qcp_copy_") and params == [c.group(1), c.group(2)]:
                seen.add(name)
            else:
                bad.append((name, "copy form"))
            continue
        f = re.fullmatch(r"(?:\*\((\w+)\) = )?(\w+)\((.*)\)", body)
        if not f:
            bad.append((name, "not a forwarder"))
            continue
        out, intr, args = f.group(1), f.group(2), f.group(3)
        argn = []
        for a in (args.split(", ") if args else []):
            am = re.fullmatch(r"\*?\((\w+)\)", a)
            if not am:
                bad.append((name, "argument not a plain parameter: " + a))
                break
            argn.append(am.group(1))
        else:
            want = params[1:] if out else params
            if out is not None and out != params[0]:
                bad.append((name, "result not written through the first parameter"))
            elif argn != want:
                bad.append((name, "arguments differ from parameters in order/multiplicity: %s vs %s" % (argn, want)))
            elif not name.startswith(pre) or intr != intr_pre + name[len(pre):]:
                bad.append((name, "forwards to %s" % intr))
            else:
                seen.add(name)
    for m in re.finditer(r"^static inline void (qcp_p_copy_\w+)\((\w+) \*(\w+), const (\w+) \*(\w+)\) \{ \*(\w+) = \*(\w+); \}$", t, re.M):
        if m.group(2) == m.group(4) and m.group(6) == m.group(3) and m.group(7) == m.group(5):
            seen.add(m.group(1))
        else:
            bad.append((m.group(1), "copy function form"))
    missing = sorted(c for c in called if c.startswith(("qcpo_", "qcp_p_", "qcp_copy_")) and c not in seen)
    if bad or missing:
        print("closure: wrapper bodies not plain forwarders:", bad, "not found in tool header:", missing)
    return (not bad and not missing), len(seen)


def stage_closure(led, res):
    """Calls inside the annotated RVV kernel must be contract-library intrinsics (declared with a contract) or defined+proved."""
    ann = open(P("proof", "units", "rvv", "kernel.c.in")).read()
    hdr = open(P("contracts", "rvv", "rvv_contracts.h.in")).read()
    declared = set(re.findall(r"^[A-Za-z_][\w \*]*?\b(\w+)\(", hdr, re.M))
    body = re.sub(r"/\*.*?\*/", "", ann, flags=re.S)
    k = body.index("{")
    body = body[k:]
    called = set(re.findall(r"\b((?:qcp_p_|__riscv_)\w+|assert)\s*\(", body))
    called.discard("assert")
    res["rvv_calls"] = sorted(called)
    missing = sorted(c for c in called if c not in declared)
    if missing:
        print("closure: undeclared callees", missing)
        return False
    wok, nw = wrapper_forms(os.path.join(RUN, "lowered", "rvv", "qcp_rvv_ptr_ops.h"), "rvv", called)
    res["rvv_wrappers_checked"] = nw
    if not wok:
        return False
    covered = set(led["intrinsic_contract_libraries"]["rvv"]["intrinsics"])
    unc = sorted(c for c in called if c not in covered)
    if unc:
        print("closure: callee without ledger entry (difftest mapping)", unc)
        return False
    # x86: every call of the lowered AVX2 kernel is a declared contract-library intrinsic mapped to a difftested named function
    lowx = open(os.path.join(RUN, "lowered", "x86", "qs8-vprelu-avx2-u16.normalized.c")).read()
    body = re.sub(r"//[^\n]*|/\*.*?\*/", "", lowx, flags=re.S)
    k = body.index("xnn_qs8_vprelu_ukernel__avx2_u16")
    body = body[body.index("{", k):]
    calledx = set(re.findall(r"\b((?:qcpo_|qcp_copy_)\w+|assert|qcp_assert)\s*\(", body))
    calledx.discard("assert")
    # every identifier followed by '(' must be a known callee (no unproved helper functions)
    idents = set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", body)) - {"if", "for", "while", "sizeof", "assert", "INT32_C", "XNN_UNLIKELY"}  # XNN_UNLIKELY(c) is a macro, (!!(c)) in proof/units/avx2/include/src/xnnpack/common.h
    other = sorted(i for i in idents if i not in calledx and not i.startswith("__m"))
    if other:
        print("closure: x86 kernel calls functions that are not contract-library intrinsics", other)
        return False
    declx = set(re.findall(r"^[A-Za-z_][\w \*]*?\b(\w+)\(", open(P("contracts", "x86", "x86_decls.h")).read(), re.M))
    res["x86_calls"] = sorted(calledx)
    wok, nw = wrapper_forms(os.path.join(RUN, "lowered", "x86", "qcp_x86_ptr_ops.h"), "x86", calledx - {"qcp_assert"})
    res["x86_wrappers_checked"] = nw
    if not wok:
        return False
    miss = sorted(c for c in calledx if c not in declx)
    if miss:
        print("closure: x86 callee without declared contract", miss)
        return False
    lib = led["intrinsic_contract_libraries"]["x86"]["intrinsics"]
    unc = sorted(c for c in calledx if c not in lib or c == "qcp_assert" and False)
    unc = [c for c in unc if c != "qcp_assert"]
    if unc:
        print("closure: x86 callee without ledger entry (difftest mapping)", unc)
        return False
    for c in calledx:
        if c == "qcp_assert":
            continue
        d = lib[c]["difftest"].split(" ")[0]
        if d != "n/a" and d not in set(led["difftest"]["x86_functions"]):
            print("closure: x86 difftest entry not in the difftest function list", c, d)
            return False
    return True


GIB = 1 << 30


def avx_strategy(log):
    """Regenerate the AVX strategy goal with StrategyCheck and compile goal + hand proof into run/build/PreluAvx (idempotent)."""
    pa = os.path.join(RUN, "build", "PreluAvx")
    if os.path.exists(os.path.join(pa, "avx_char_strategy_proof.vo")):
        return True
    os.makedirs(pa, exist_ok=True)
    qs = [(os.path.abspath(q), n) for q, n in QS] + [(os.path.abspath(pa), "PreluAvx")]
    qcp_dir = os.path.dirname(os.path.realpath(subprocess.check_output([ENV, "which", "qcp"], text=True).strip()))
    if sh([os.path.join(qcp_dir, "StrategyCheck"), "--arch=64", "--endian=little", "--no-exec-info", "--input-file=" + P("proof", "c", "PreluAvx", "avx_char.strategies"),
           "--coq-output-dir=" + pa, "--coq-logic-path=PreluAvx"], log) != 0:
        return False
    shutil.copy(P("proof", "coq", "PreluAvx", "avx_char_strategy_proof.v"), pa)
    for f in ("avx_char_strategy_goal.v", "avx_char_strategy_proof.v"):
        if coqc(os.path.abspath(os.path.join(pa, f)), qs, log) != 0:
            print("avx strategy failed", f)
            return False
    return True


def stage_avx2_vc(led, res):
    """QCP on the AVX2 kernel (rule-tool output + contract + invariant + cuts), then every verification condition proved in 32 parallel Part files,
    then a module Checked_flat : flat_goal.VC_Correct assembling them; Print Assumptions of every VC against the allowlist."""
    d = os.path.join(RUN, "avx2")
    o = os.path.join(d, "o")
    os.makedirs(o, exist_ok=True)
    log = os.path.join(RUN, "logs", "avx2.log")
    norm = os.path.join(RUN, "lowered", "x86", "qs8-vprelu-avx2-u16.normalized.c")
    if not os.path.exists(norm):
        print("avx2_vc: needs the lowering stage output", norm)
        return False
    if subprocess.call([sys.executable, P("proof", "gen", "gen_avx_unit.py"), PKG, norm, d]) != 0:
        return False
    os.makedirs(o, exist_ok=True)
    flat = os.path.join(o, "flat.c")
    if subprocess.call(["gcc", "-E", "-P", "-CC", "-nostdinc", "-I", os.path.join(d, "inc"), os.path.join(d, "unit.c"), "-o", flat]) != 0:
        return False
    if not avx_strategy(log):
        return False
    ns = "PreluAvxU"
    pa = os.path.join(RUN, "build", "PreluAvx")
    qs = [(os.path.abspath(q), n) for q, n in QS] + [(os.path.abspath(pa), "PreluAvx"), (os.path.abspath(d), ns),
                                                           (os.path.abspath(os.path.join(d, "parts")), "PreluAvxParts")]
    qlog = os.path.join(RUN, "logs", "avx2.qcp.log")
    rc = sh(["timeout", "7200", "prlimit", "--as=%d" % (96 * GIB), "qcp", "--arch=64", "--endian=little", "--no-float-finite-vc", "--no-exec-info",
             "--input-file=" + flat, "--coq-output-dir=" + o, "--coq-logic-path=" + ns, "-slp", P("proof", "c", "PreluAvx"), "PreluAvx"], qlog)
    if rc != 0 or "Successfully finished symbolic execution" not in open(qlog).read():
        print("avx2_vc: qcp failed or did not finish symbolic execution, rc=%d, log %s" % (rc, qlog))
        return False
    gp = os.path.join(o, "flat_goal.v")
    if not os.path.exists(gp) or os.path.getsize(gp) == 0:
        print("avx2_vc: empty flat_goal.v")
        return False
    shutil.copy(gp, os.path.join(d, "flat_goal.v"))
    shutil.copy(P("proof", "coq", "PreluAvx", "Model.v"), os.path.join(d, "Model.v"))
    for f in ("Model.v", "flat_goal.v"):
        if coqc(os.path.abspath(os.path.join(d, f)), qs, log, (7200, 32 * GIB)) != 0:
            print("avx2_vc: coqc failed", f)
            return False
    parts = os.path.join(d, "parts")
    os.makedirs(parts, exist_ok=True)
    nparts = 32
    r = subprocess.run([sys.executable, P("proof", "gen", "gen_body_avx.py"), os.path.join(d, "flat_goal.v"), P("proof", "coq", "PreluAvx", "hand.v.in"),
                        P("proof", "coq", "PreluAvx", "parts_header.v.in"), P("proof", "coq", "PreluAvx", "checked_header.v.in"), parts, str(nparts), ns],
                       capture_output=True, text=True)
    if r.returncode != 0:
        print("avx2_vc: gen_body_avx failed", r.stdout, r.stderr)
        return False
    nvc = len(open(os.path.join(parts, "names.txt")).read().split())
    texts = {f: open(os.path.join(parts, f)).read() for f in os.listdir(parts) if f.endswith(".v")}
    # Checked.v must not contain proofs; the Part files must not contain Admitted/Axiom/Parameter
    for f, t in texts.items():
        if re.search(r"\b(Admitted|Admit|admit|Axiom|Parameter|Abort|Hypothesis|Variable)\b", t):
            print("avx2_vc: forbidden command in", f)
            return False

    def one(k):
        src = os.path.join(parts, "Part%02d.v" % k)
        out = os.path.join(RUN, "logs", "avx2.part%02d.log" % k)
        open(out, "w").close()
        rc = coqc(os.path.abspath(src), qs, out, (7200, 32 * GIB))
        return k, rc, out
    with cf.ThreadPoolExecutor(max_workers=JOBS) as ex:
        results = list(ex.map(one, range(nparts)))
    bad_parts = [k for k, rc, _ in results if rc != 0]
    if bad_parts:
        print("avx2_vc: Part compile failed:", bad_parts, "logs", [r[2] for r in results if r[1] != 0])
        return False
    allow = allowlist()
    unexpected = set()
    nass = 0
    for _, _, out in results:
        t = open(out).read()
        nass += len(re.findall(r"^Axioms:|^Closed under the global context", t, re.M))
        ok, bad = assumptions_ok(t, allow)
        unexpected |= set(bad)
    chk = os.path.join(parts, "Checked.v")
    out = os.path.join(RUN, "logs", "avx2.checked.log")
    open(out, "w").close()
    if coqc(os.path.abspath(chk), qs, out, (7200, 32 * GIB)) != 0:
        print("avx2_vc: Checked.v (module ascription to VC_Correct) failed, log", out)
        return False
    res["avx2_vc"] = {"vcs": nvc, "assumption_reports": nass, "unexpected_axioms": sorted(unexpected), "parts": nparts}
    if nass != nvc:
        print("avx2_vc: expected %d Print Assumptions reports, saw %d" % (nvc, nass))
        return False
    return not unexpected


def stage_bridge(led, res):
    """spec.c + bridge.c + compare.c: QCP on `equivalent`, every verification condition proved (hand.v or the uniform tactic), no Admitted, assumptions in allowlist."""
    d = os.path.join(RUN, "build", "PreluBridge")
    os.makedirs(d, exist_ok=True)
    pa = os.path.join(RUN, "build", "PreluBrStrat")
    os.makedirs(pa, exist_ok=True)
    log = os.path.join(RUN, "logs", "bridge.log")
    unit = os.path.join(RUN, "bridge_unit.c")
    if subprocess.call([sys.executable, P("proof", "gen", "bridge_unit.py"), P("spec.c"), P("proof", "bridge", "bridge.c"), P("proof", "bridge", "compare.c"), unit]) != 0:
        return False
    flat = os.path.join(d, "flat.c")
    if subprocess.call(["gcc", "-E", "-P", "-CC", "-nostdinc", unit, "-o", flat]) != 0:
        return False
    qs = [(os.path.abspath(q), n) for q, n in QS] + [(os.path.abspath(pa), "PreluBrStrat"), (os.path.abspath(d), "PreluBridge")]
    qcp_dir = os.path.dirname(os.path.realpath(subprocess.check_output([ENV, "which", "qcp"], text=True).strip()))
    if sh([os.path.join(qcp_dir, "StrategyCheck"), "--arch=64", "--endian=little", "--no-exec-info", "--input-file=" + P("proof", "c", "PreluBridge", "avx_char.strategies"),
           "--coq-output-dir=" + pa, "--coq-logic-path=PreluBrStrat"], log) != 0:
        return False
    shutil.copy(P("proof", "coq", "PreluBridge", "avx_char_strategy_proof.v"), pa)
    for f in ("avx_char_strategy_goal.v", "avx_char_strategy_proof.v"):
        if coqc(os.path.abspath(os.path.join(pa, f)), qs, log) != 0:
            print("bridge: strategy failed", f)
            return False
    if sh(["qcp", "--arch=64", "--endian=little", "--no-float-finite-vc", "--no-exec-info", "--input-file=" + flat, "--coq-output-dir=" + d,
           "--coq-logic-path=PreluBridge", "-slp", P("proof", "c", "PreluBridge"), "PreluBrStrat"], log) != 0:
        print("bridge: qcp failed")
        return False
    if coqc(os.path.abspath(os.path.join(d, "flat_goal.v")), qs, log) != 0:
        return False
    chk = os.path.join(d, "Checked.v")
    if subprocess.call([sys.executable, P("proof", "gen", "gen_bridge_body.py"), os.path.join(d, "flat_goal.v"), P("proof", "coq", "PreluBridge", "header.v"),
                        P("proof", "coq", "PreluBridge", "hand.v"), chk]) != 0:
        return False
    names = open(chk + ".names").read().split()
    text = open(chk).read()
    if re.search(r"\b(Admitted|Admit|Axiom|Parameter|Abort)\b", text):
        print("bridge: Admitted/Axiom/Parameter/Abort in Checked.v")
        return False
    out = os.path.join(RUN, "logs", "bridge.checked.log")
    open(out, "w").close()
    if coqc(os.path.abspath(chk), qs, out) != 0:
        print("bridge: coqc Checked.v failed, log", out)
        return False
    ok, bad = assumptions_ok(open(out).read(), allowlist())
    res["bridge"] = {"vcs": len(names), "unexpected_axioms": bad}
    return ok


def stage_witness(led, res):
    """Non-emptiness: the Require of spec.c::equivalent (read off QCP's own initial verification condition) is satisfiable by a concrete state."""
    flat_goal = os.path.join(RUN, "build", "PreluBridge", "flat_goal.v")
    if not os.path.exists(flat_goal):
        print("witness: needs the bridge stage (flat_goal.v)")
        return False
    d = os.path.join(RUN, "build", "witness")
    os.makedirs(d, exist_ok=True)
    stmt = os.path.join(d, "stmt.v")
    if subprocess.call([sys.executable, P("proof", "gen", "witness_stmt.py"), flat_goal, P("spec.c"), stmt]) != 0:
        return False
    proof = open(P("proof", "witness", "NonEmpty.v")).read()
    if re.search(r"\b(Admitted|Admit|Axiom|Parameter|Abort|Hypothesis|Variable)\b", re.sub(r"\(\*.*?\*\)", "", proof, flags=re.S)):
        print("witness: Admitted/Axiom/Parameter/Abort in NonEmpty.v")
        return False
    src = os.path.join(d, "Witness.v")
    with open(src, "w") as f:
        f.write(open(P("proof", "witness", "hdr.v")).read() + "\n" + open(stmt).read() + "\n" + proof +
                "\nDefinition witness_check : equivalent_pre_satisfiable := equivalent_pre_nonempty.\nPrint Assumptions witness_check.\n")
    out = os.path.join(RUN, "logs", "witness.log")
    open(out, "w").close()
    if coqc(os.path.abspath(src), [], out) != 0:
        print("witness: coqc failed, log", out)
        return False
    ok, bad = assumptions_ok(open(out).read(), allowlist())
    res["witness"] = {"unexpected_axioms": bad}
    return ok


TOK = re.compile(r"[A-Za-z_]\w*|\d+|::|->|<=|>=|==|!=|&&|\|\||\S")
K_AVX, K_RVV = "xnn_qs8_vprelu_ukernel__avx2_u16", "xnn_qs8_vprelu_ukernel__rvv_u1v"


def decl_contract(text, name, follow):
    """tokens of `void <name>(signature) /*@ With ... */` (whitespace is the only thing normalised: tokenised comparison);
    `follow` is the character that must come right after the contract: '{' (definition, a proved kernel) or ';' (prototype with a contract)."""
    occ = [m.start() for m in re.finditer(r"\bvoid\s+%s\s*\(" % name, text)]
    if len(occ) != 1:
        return None, "function %s declared/defined %d times" % (name, len(occ))
    i = occ[0]
    j = text.index("/*@", i)
    k = text.index("*/", j) + 2
    if text[k:].lstrip()[:1] != follow:
        return None, "contract of %s is followed by %r, expected %r" % (name, text[k:].lstrip()[:1], follow)
    if ";" in text[i:j] or "{" in text[i:j]:
        return None, "contract of %s is not directly after the signature" % name
    return TOK.findall(text[i:k]), None


def strip_comments(t):
    return re.sub(r"//[^\n]*|/\*.*?\*/", "", t, flags=re.S)


def stage_contract_eq(led, res):
    """Gate rule 1: the contract each kernel was PROVED with (the QCP unit of rvv_vc / avx2_vc) equals, token for token, the contract the
    comparator/spec proof CALLS it with (the bridge unit).  Function name and signature are part of the compared text."""
    bridge = os.path.join(RUN, "build", "PreluBridge", "flat.c")
    units = {K_AVX: [os.path.join(RUN, "avx2", "o", "flat.c")], K_RVV: [os.path.join(RUN, "rvv%d" % V, "o", "flat.c") for V in VLENS]}
    for f in [bridge] + sum(units.values(), []):
        if not os.path.exists(f):
            print("contract_eq: needs the output of the kernel and bridge stages:", f)
            return False
    btxt = open(bridge).read()
    ok = True
    out = {}
    for name, files in units.items():
        bt, err = decl_contract(btxt, name, ";")
        if bt is None:
            print("contract_eq: bridge:", err)
            return False
        for f in files:
            ut, err = decl_contract(open(f).read(), name, "{")
            if ut is None:
                print("contract_eq:", f, err)
                return False
            same = ut == bt
            out["%s @ %s" % (name, os.path.relpath(f, RUN))] = {"tokens": len(ut), "equal": same}
            if not same:
                k = next((i for i, (a, b) in enumerate(zip(ut, bt)) if a != b), min(len(ut), len(bt)))
                print("contract_eq: contract of %s differs between proof unit %s and bridge near token %d: %r vs %r" % (name, f, k, ut[k - 3:k + 3], bt[k - 3:k + 3]))
                ok = False
    # the Coq names the contracts mention must denote the same constants in all units: the same imports
    for f in [bridge] + sum(units.values(), []):
        if "Import Coq Require Import PreluSpec.PreluSpec" not in open(f).read():
            print("contract_eq: %s does not import PreluSpec.PreluSpec (prelu_list)" % f)
            ok = False
    # spec.c itself declares no kernel (the callees' contracts live only in bridge.c)
    if re.search(r"void\s+xnn_qs8_vprelu_ukernel__\w+\s*\(", open(P("spec.c")).read()):
        print("contract_eq: spec.c declares a kernel")
        ok = False
    # the proved AVX2 program = the tool output up to comments (only contract/invariant/cut annotations were added)
    norm = open(os.path.join(RUN, "lowered", "x86", "qs8-vprelu-avx2-u16.normalized.c")).read()
    unit = open(os.path.join(RUN, "avx2", "unit.c")).read()
    cut = lambda t: TOK.findall(strip_comments(t[t.index("void " + K_AVX + "("):]))
    pe = cut(norm) == cut(unit)
    out["avx2 proved program == tool output (comments removed)"] = {"equal": pe}
    if not pe:
        print("contract_eq: the AVX2 unit's program differs from the tool output beyond comments")
        ok = False
    res["contract_eq"] = out
    return ok


STAGES = [("identity", stage_identity), ("lowering", stage_lowering), ("coq_core", stage_coq_core), ("difftest", stage_difftest),
          ("rvv_vc", stage_rvv_vc), ("closure", stage_closure), ("avx2_vc", stage_avx2_vc), ("bridge", stage_bridge), ("witness", stage_witness),
          ("contract_eq", stage_contract_eq)]


def tree_sha():
    """sha256 over (relative path, content hash) of every file of the package (so a copied package can be shown identical)."""
    h = hashlib.sha256()
    for root, dirs, files in sorted(os.walk(PKG)):
        dirs[:] = sorted(d for d in dirs if d != "__pycache__")
        for f in sorted(files):
            full = os.path.join(root, f)
            h.update(os.path.relpath(full, PKG).encode() + b"\0" + hashlib.sha256(open(full, "rb").read()).digest())
    return h.hexdigest()


def die(msg):
    print("check.py: " + msg, file=sys.stderr)
    print(__doc__, file=sys.stderr)
    sys.exit(64)


def main():
    global RUN, JOBS, QS
    argv = sys.argv[1:]
    run_dir, only, jobs = None, None, 32
    i = 0
    while i < len(argv):
        a = argv[i]
        if a.startswith("--update"):
            die("there is no %s option (formal runs never update recorded results)" % a)
        if a == "--run-dir" and i + 1 < len(argv):
            run_dir, i = argv[i + 1], i + 2
        elif a.startswith("--run-dir="):
            run_dir, i = a.split("=", 1)[1], i + 1
        elif a == "--jobs" and i + 1 < len(argv):
            jobs, i = int(argv[i + 1]), i + 2
        elif a == "--only" and i + 1 < len(argv):
            only, i = argv[i + 1].split(","), i + 2
        else:
            die("unknown or incomplete argument " + a)
    if run_dir is None:
        die("--run-dir <empty or non-existent directory> is required")
    run_dir = os.path.abspath(run_dir)
    if run_dir == PKG or run_dir.startswith(PKG + os.sep):
        die("--run-dir must be outside the package")
    if os.path.exists(run_dir) and (not os.path.isdir(run_dir) or os.listdir(run_dir)):
        die("--run-dir %s exists and is not an empty directory" % run_dir)
    names = [n for n, _ in STAGES]
    if only is not None and not set(only) <= set(names):
        die("unknown stage in --only: %s (stages: %s)" % (sorted(set(only) - set(names)), names))
    if "QCP_COQ_FLAGS" not in os.environ:
        os.execv(ENV, [ENV, sys.executable] + sys.argv)
    RUN, JOBS = run_dir, jobs
    QS = [(os.path.join(RUN, "build", d), d) for d in QS_DIRS]
    os.makedirs(os.path.join(RUN, "logs"))
    led = json.load(open(P("ledger.json")))
    import shlex
    import time
    status = {"command_line": " ".join(shlex.quote(a) for a in [sys.executable] + sys.argv), "argv": [sys.executable] + sys.argv,
              "package": PKG, "run_dir": RUN, "jobs": JOBS, "only": only, "partial": only is not None, "passed": False, "state": "running",
              "started": time.strftime("%Y-%m-%d %H:%M:%S"), "check_py_sha256": sha(os.path.abspath(__file__)),
              "ledger_sha256": sha(P("ledger.json")), "tool_sha256": sha(TOOL), "package_tree_sha256": tree_sha(),
              "original_inequivalence": led["main_result"]["original_inequivalence"]}
    write_status = lambda: json.dump(status, open(os.path.join(RUN, "status.json"), "w"), indent=1)
    write_status()
    res, summary = {}, {}
    for name, fn in STAGES:
        if only and name not in only:
            continue
        print("== stage", name, flush=True)
        try:
            ok = bool(fn(led, res))
        except Exception as e:  # a crashing stage is a failing stage
            print("stage", name, "raised", repr(e))
            ok = False
        summary[name] = "PASS" if ok else "FAIL"
        print("== stage", name, summary[name], flush=True)
    res["summary"] = summary
    json.dump(res, open(os.path.join(RUN, "result.json"), "w"), indent=1)
    print(json.dumps(summary, indent=1))
    allpass = all(v == "PASS" for v in summary.values()) and len(summary) > 0
    status.update({"stages": summary, "finished": time.strftime("%Y-%m-%d %H:%M:%S"), "state": "partial" if only is not None else "complete",
                   "passed": allpass and only is None})
    status["rc"] = 0 if status["passed"] else (2 if (allpass and only is not None) else 1)
    write_status()
    print("status.json: passed=%s partial=%s rc=%d" % (status["passed"], status["partial"], status["rc"]))
    sys.exit(status["rc"])


if __name__ == "__main__":
    main()
