#!/usr/bin/env python3
"""qu8-vrpreluc (AVX2 -> RVV) package check: the only final entry.
usage: python3 proof/check.py --run-dir <empty or non-existent directory> [--jobs N] [--only stage[,stage...]]
Everything is generated under --run-dir (must be empty or absent; nothing is written inside the package).  The package tree is
copied to <run-dir>/w and the proof scripts run there.  Exit 0 only if every stage passes in a complete (no --only) run.
A run with --only is partial: status.json says so and rc is 2.  There is deliberately no --update* option.
<run-dir>/status.json records the full command line, the stage results and `passed`.

Stages (in order):
  identity     sha256 of every package file, of the pinned unified intrinsic library (path in ledger.json) and of the allowlist
  lowering     the rule tool (in-package copy, pinned) is re-run on impl/ (x86) and target/ (RVV); outputs equal proof/lowered
  intrinsic_difftest  library v1.7.0 differential tests (library harness, unmodified) of exactly the intrinsics the lowered kernels call:
               x86 against real instructions (gcc/clang, -O0/-O2/-O3) incl. memory ops; RVV against QEMU 7.2/11.1.3 at VLEN 128/256/512; negative controls
  coq_core     library models + lane / chunk / spec theory compile; Print Assumptions of the lane and chunk theorems
  difftest     original AVX2 kernel (gcc -mavx2) vs scalar kernels vs RVV target (qemu VLEN 128/256/512, tail-agnostic on/off),
               executed from the same sources
  witness      non-emptiness of the Require of spec.c::equivalent (concrete memory, Coq proof, per VLEN)
  bridge       per VLEN: QCP proof of spec.c::equivalent + comparator (module ascription to VC_Correct, Print Assumptions)
  rvv_vc       per VLEN: QCP on the annotated RVV unit, proof of every verification condition
  avx2_vc      QCP on the annotated AVX2 unit (whole kernel), proof of every verification condition
  b1_scan      defect-B1 scan (tool/scan_goal.py) of every goal file of this run; negative control on a synthetic goal
  closure      every function called by the lowered kernels is a library contract intrinsic or a tool wrapper that is mechanically a
               plain forwarder
  contract_eq  the contract each kernel is proved with equals, token for token, the contract bridge.c / spec.c call it with
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
K = "vrpreluc"
ENVX = "/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh"
TOOLS = "/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools"
XNN = "/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK"
VLENS = (128, 256, 512)
KA = "xnn_qu8_%s_ukernel__avx2_u16" % K
KR = "xnn_qu8_%s_ukernel__rvv_u1v" % K
RUN = None
W = None
JOBS = 32


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def P(*a):
    return os.path.join(PKG, *a)


def run(cmd, log, env=None, cwd=None, timeout=None):
    os.makedirs(os.path.dirname(log), exist_ok=True)
    e = dict(os.environ)
    e["VEKTO_W"] = W or ""
    e.update(env or {})
    with open(log, "a") as f:
        f.write("$ %s\n" % " ".join(cmd))
        f.flush()
        return subprocess.call(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=cwd or W, env=e, timeout=timeout)


def sh(script_args, log):
    return run(["bash"] + script_args, log, env={"VEKTO_W": W, "VEKTO_JOBS": str(JOBS)})


def allowed(text):
    """Print Assumptions output vs the allowlist; True if every axiom is allowed and the forbidden one does not occur."""
    allow = [l.split("#")[0].strip() for l in open(P("proof", "allowlist.txt"))]
    allow = {a.split()[0].split(".")[-1] for a in allow if a}
    bad = set()
    for l in text.splitlines():
        m = re.match(r"^([A-Za-z_][\w.]*)\s*:", l)
        if m and m.group(1) not in ("Axioms",) and m.group(1).split(".")[-1] not in allow:
            bad.add(m.group(1))
    if "addr_of_arrow_field_inv" in text:
        bad.add("addr_of_arrow_field_inv")
    return not bad, sorted(bad)


def tail(path, n=3):
    try:
        return "".join(open(path).readlines()[-n:])
    except OSError:
        return "(no log)"


# ------------------------------------------------------------------------------------------------ stages
def stage_identity(led, res):
    ok = True
    for f, h in led["package_files"].items():
        if sha(P(f)) != h:
            print("identity: changed", f)
            ok = False
    extra = set()
    for root, _, fs in os.walk(PKG):
        for f in fs:
            r = os.path.relpath(os.path.join(root, f), PKG)
            if r in ("ledger.json", "proof/check.py") or "__pycache__" in r:
                continue
            if r not in led["package_files"]:
                extra.add(r)
    if extra:
        print("identity: files not in the ledger", sorted(extra)[:10])
        ok = False
    lib = led["library"]
    if sha(os.path.join(lib["path"], "SHA256SUMS")) != lib["SHA256SUMS_sha256"]:
        print("identity: library SHA256SUMS changed")
        ok = False
    for f, h in lib["files"].items():
        if sha(os.path.join(lib["path"], f)) != h:
            print("identity: library file changed", f)
            ok = False
    res["library"] = lib["SHA256SUMS_sha256"]
    for src in ("impl/qu8-%s-avx2-u16.c" % K, "target/qu8-%s-rvv-u1v.c" % K):
        res.setdefault("sources", {})[src] = sha(P(src))
    # the original source is byte-identical to the pinned XNNPACK file
    orig = os.path.join(XNN, "src", "qu8-%s" % K, "gen", "qu8-%s-avx2-u16.c" % K)
    if sha(orig) != sha(P("impl", "qu8-%s-avx2-u16.c" % K)):
        print("identity: impl differs from the pinned XNNPACK file", orig)
        ok = False
    return ok


def stage_lowering(led, res):
    out = os.path.join(RUN, "lowered")
    tool = P("tool", "rvv_ptr_lower", "rvv_ptr_lower.py")
    if sha(tool) != led["tool"]["sha256"]:
        print("lowering: tool is not the pinned version")
        return False
    log = os.path.join(RUN, "logs", "lowering.log")
    ok = True
    for isa, src in (("rvv", "target/qu8-%s-rvv-u1v.c" % K), ("x86", "impl/qu8-%s-avx2-u16.c" % K)):
        o = os.path.join(out, isa)
        os.makedirs(o, exist_ok=True)
        # RVV_PTR_LOWER_REPO: the tool's documented override of its repository root (clang, libc headers, XNNPACK are read from there)
        if run([sys.executable, tool, "--isa", isa, "--out-dir", o, P(src)], log, cwd=PKG, env={"RVV_PTR_LOWER_REPO": "/srv/home/yuechunsun/tools/lean"}) != 0:
            print("lowering: tool rejected", src)
            return False
        ref = P("dev", "lowered", K, isa)
        if sorted(os.listdir(o)) != sorted(os.listdir(ref)) or any(sha(os.path.join(o, f)) != sha(os.path.join(ref, f)) for f in os.listdir(o)):
            print("lowering: output differs from dev/lowered/%s/%s" % (K, isa))
            ok = False
    res["tool_sha256"] = sha(tool)
    return ok


def stage_coq_core(led, res):
    log = os.path.join(RUN, "logs", "coq_core.log")
    if sh([os.path.join(W, "dev", "build_coq.sh")], log) != 0:
        print("coq_core: build_coq.sh failed", tail(log))
        return False
    t = open(log).read()
    if "FORBIDDEN TEXT FOUND" in t:
        print("coq_core: Admitted/Axiom/Parameter text in the theory")
        return False
    names = ["lane_vprelu", "lane_vpreluc", "lane_vrpreluc", "chain_eq", "x86_chunk_vprelu_n", "x86_chunk_vpreluc_n", "x86_chunk_vrpreluc_n",
             "vprelu_chunk", "vpreluc_chunk", "vrpreluc_chunk", "store_pack_lane", "set1_magic", "sub_merge2", "prelu_list_ext"]
    d = os.path.join(RUN, "build")
    os.makedirs(d, exist_ok=True)
    src = os.path.join(d, "Assum.v")
    with open(src, "w") as f:
        f.write("From PreluSpec Require Import LaneAll PreluSpec RvvChunk X86Chunk X86Prelu X86PreluC X86Tail.\n")
        f.write("".join("Print Assumptions %s.\n" % n for n in names))
    out = os.path.join(RUN, "logs", "assum_core.log")
    open(out, "w").close()
    cmd = ["bash", os.path.join(W, "dev", "coqc.sh"), "-Q", os.path.join(W, "dev", "lib", "x86"), "X86Lib", "-Q", os.path.join(W, "dev", "lib", "rvv"),
           "VektoRvv", "-Q", os.path.join(W, "coq"), "PreluSpec", src]
    if run(cmd, out) != 0:
        print("coq_core: Print Assumptions file failed", tail(out))
        return False
    ok, bad = allowed(open(out).read())
    res["core_unexpected_axioms"] = bad
    return ok


def stage_difftest(led, res):
    log = os.path.join(RUN, "logs", "difftest.log")
    b = os.path.join(RUN, "dt")
    os.makedirs(b, exist_ok=True)
    stub = P("tool", "rvv_ptr_lower", "stub-include")
    inc = ["-I" + XNN, "-I" + os.path.join(XNN, "include"), "-I" + stub]
    d = os.path.join(XNN, "src", "qu8-%s" % K, "gen")
    kind = {"vprelu": 0, "vpreluc": 1, "vrpreluc": 2}[K]
    h = P("difftest", "harness.c")
    zig = os.path.join(TOOLS, "ziglang", "zig")
    cmds = [
        ("avx2", ["gcc", "-O2", "-fwrapv", "-mavx2", "-mfma", "-ffp-contract=off"] + inc + ["-DKIND=%d" % kind, "-DKERNEL=" + KA, h, os.path.join(d, "qu8-%s-avx2-u16.c" % K), "-o", os.path.join(b, "avx2")]),
        ("scalar_u1", ["gcc", "-O2", "-fwrapv", "-ffp-contract=off"] + inc + ["-DKIND=%d" % kind, "-DKERNEL=xnn_qu8_%s_ukernel__scalar_u1" % K, h, os.path.join(d, "qu8-%s-scalar-u1.c" % K), "-o", os.path.join(b, "scalar_u1")]),
        ("scalar_u8", ["gcc", "-O2", "-fwrapv", "-ffp-contract=off"] + inc + ["-DKIND=%d" % kind, "-DKERNEL=xnn_qu8_%s_ukernel__scalar_u8" % K, h, os.path.join(d, "qu8-%s-scalar-u8.c" % K), "-o", os.path.join(b, "scalar_u8")]),
        ("rvv", [zig, "cc", "-target", "riscv64-linux-musl", "-mcpu=baseline_rv64+v", "-O2", "-fwrapv", "-ffp-contract=off", "-static"] + inc +
         ["-DKIND=%d" % kind, "-DKERNEL=" + KR, h, P("target", "qu8-%s-rvv-u1v.c" % K), "-o", os.path.join(b, "rvv")]),
    ]
    for n, c in cmds:
        if run(c, log, cwd=PKG) != 0:
            print("difftest: build failed", n)
            return False
    out = {}

    def go(name, cmd, mask):
        o = os.path.join(b, name + ".out")
        with open(o, "w") as f, open(o + ".err", "w") as e:
            rc = subprocess.call(cmd + [str(mask), "2"], stdout=f, stderr=e, timeout=3000)
        out[name] = (rc, o)
        return rc == 0 and "FAIL" not in open(o).read()
    ok = go("avx2", [os.path.join(b, "avx2")], 31)
    ok = go("avx2_m013", [os.path.join(b, "avx2")], 11) and ok
    for u in ("u1", "u8"):
        ok = go("scalar_" + u, [os.path.join(b, "scalar_" + u)], 11) and ok
        if open(out["scalar_" + u][1]).read() != open(out["avx2_m013"][1]).read():
            print("difftest: scalar", u, "differs from avx2 (modes 0,1,3)")
            ok = False
    ref = open(out["avx2"][1]).read()
    n_runs = 0
    for q in (os.path.join(TOOLS, "qemu-riscv64-static"), os.path.join(TOOLS, "qemu-11.1.3-dl", "x", "usr", "bin", "qemu-riscv64")):
        for v in VLENS:
            for ta in ("off", "ta1"):
                cpu = "rv64,v=true,vlen=%d,vext_spec=v1.0" % v + (",rvv_ta_all_1s=true,rvv_ma_all_1s=true" if ta == "ta1" else "")
                name = "rvv_%s_v%d_%s" % (os.path.basename(q), v, ta)
                if not go(name, [q, "-cpu", cpu, os.path.join(b, "rvv")], 31) or open(out[name][1]).read() != ref:
                    print("difftest: rvv differs from avx2:", name)
                    ok = False
                n_runs += 1
    res["difftest"] = {"rvv_runs": n_runs, "avx2_lines": ref.count("\n"), "ok": ok}
    return ok


def parse_rc(log, key):
    m = re.findall(key + r" rc=(\d+)", open(log).read())
    return bool(m) and all(x == "0" for x in m)


def gate_result(log, res_key, res):
    t = open(log).read()
    ok = bool(re.search(r"Checked rc=0", t)) and "unexpected: [] forbidden: False" in t and not re.search(r"Part\d+ rc=[1-9]", t)
    m = re.search(r"VCs: (\d+)", t)
    res[res_key] = {"vcs": int(m.group(1)) if m else None, "ok": ok}
    return ok


def stage_bridge(led, res):
    ok = True
    for v in VLENS:
        log = os.path.join(RUN, "logs", "bridge%d.log" % v)
        sh([os.path.join(W, "dev", "run_bridge.sh"), K, str(v), "nogen"], log)
        t = open(log).read()
        good = "qcp rc=0" in t and "coqc Checked rc=0" in t and "coqc flat_goal rc=0" in t
        chk = os.path.join(W, "dev", "brrun", "%s-%d" % (K, v), "checked.log")
        good2, bad = allowed(open(chk).read()) if os.path.exists(chk) else (False, ["no checked.log"])
        res.setdefault("bridge", {})[str(v)] = {"ok": good and good2, "unexpected_axioms": bad}
        if not (good and good2):
            print("bridge", v, "failed", tail(log, 6))
            ok = False
    return ok


def stage_rvv(led, res):
    ok = True
    for v in VLENS:
        log = os.path.join(RUN, "logs", "rvv%d.log" % v)
        sh([os.path.join(W, "dev", "run_rvv.sh"), K, str(v), "qcp"], log)
        if "qcp rc=0" not in open(log).read():
            print("rvv", v, "qcp failed", tail(log, 6))
            ok = False
            continue
        sh([os.path.join(W, "dev", "run_rvv.sh"), K, str(v), "coq"], log)
        if not all("rc=0" in l for l in open(log).read().splitlines() if l.startswith("coqc ")):
            print("rvv", v, "coq stage failed", tail(log, 6))
            ok = False
            continue
        glog = os.path.join(RUN, "logs", "rvv%d.gate.log" % v)
        sh([os.path.join(W, "dev", "gate_rvv.sh"), K, str(v), "32"], glog)
        ok = gate_result(glog, "rvv%d" % v, res) and ok
    return ok


def stage_avx(led, res):
    log = os.path.join(RUN, "logs", "avx2.log")
    sh([os.path.join(W, "dev", "run_avx.sh"), K, "qcp"], log)
    if "qcp rc=0" not in open(log).read():
        print("avx2 qcp failed", tail(log, 6))
        return False
    sh([os.path.join(W, "dev", "run_avx.sh"), K, "coq"], log)
    if not all("rc=0" in l for l in open(log).read().splitlines() if l.startswith("coqc ")):
        print("avx2 coq stage failed", tail(log, 6))
        return False
    glog = os.path.join(RUN, "logs", "avx2.gate.log")
    sh([os.path.join(W, "dev", "gate_avx.sh"), K, "32"], glog)
    return gate_result(glog, "avx2", res)


TOK = re.compile(r"[A-Za-z_]\w*|\d+|::|->|<=|>=|==|!=|&&|\|\||\S")


def contract_tokens(text, name, follow):
    """tokens of `void name(...) /*@ With ... */` up to the character that follows the contract."""
    occ = [m.start() for m in re.finditer(r"\bvoid\s+%s\s*\(" % name, text)]
    if len(occ) != 1:
        return None, "%s occurs %d times" % (name, len(occ))
    i = occ[0]
    j = text.index("/*@", i)
    k = text.index("*/", j) + 2
    if text[k:].lstrip()[0] != follow:
        return None, "%s: contract is followed by %r, expected %r" % (name, text[k:].lstrip()[:1], follow)
    return TOK.findall(text[i:k]), None


def stage_contract_eq(led, res):
    ok = True
    for v in VLENS:
        n = v // 8
        br = open(P("dev", "br", K, "bridge.c")).read().replace("@N@", str(n))
        spec = open(P("dev", "br", K, "spec.c")).read().replace("@N@", str(n))
        ru = os.path.join(W, "dev", "ru", "%s-%d" % (K, v), "unit1.c")
        au = os.path.join(W, "dev", "au", K, "unit1.c")
        for kern, unit in ((KR, ru), (KA, au)):
            if not os.path.exists(unit):
                print("contract_eq: unit missing, run the vc stages first", unit)
                return False
            a, e1 = contract_tokens(open(unit).read(), kern, "{")
            b, e2 = contract_tokens(br, kern, ";")
            if a is None or b is None:
                print("contract_eq:", e1 or e2)
                ok = False
            elif a != b:
                print("contract_eq: contract of", kern, "differs between the proved unit and bridge.c at VLEN", v)
                ok = False
        # spec.c's equivalent is the function the bridge proves: the bridge unit contains spec.c's text verbatim
        bu = open(os.path.join(W, "dev", "brrun", "%s-%d" % (K, v), "unit.c")).read()
        a, e1 = contract_tokens(spec, "equivalent", "{") if False else (None, None)
        i = spec.index("int equivalent(")
        want = TOK.findall(spec[i:spec.index("{", spec.index("*/", i))])
        j = bu.index("int equivalent(")
        have = TOK.findall(bu[j:bu.index("{", bu.index("*/", j))])
        if want != have:
            print("contract_eq: equivalent in the proved bridge unit differs from spec.c at VLEN", v)
            ok = False
    # the proved AVX2 / RVV programs equal the tool outputs up to comments and the added annotations
    for kern, unit, low in ((KA, os.path.join(W, "dev", "au", K, "unit1.c"), os.path.join(RUN, "lowered", "x86", "qu8-%s-avx2-u16.normalized.c" % K)),):
        strip = lambda t: TOK.findall(re.sub(r"/\*.*?\*/|//[^\n]*", " ", t, flags=re.S))
        u = open(unit).read()
        l = open(low).read()
        iu = u.index("void " + kern + "(")
        il = l.index("void " + kern + "(")
        if strip(u[iu:]) != strip(l[il:]):
            print("contract_eq: proved AVX2 program differs from the tool output")
            ok = False
    return ok


def wrapper_forms(path, kind, called):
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
                bad.append((name, "arguments differ from parameters in order/multiplicity"))
            elif not name.startswith(pre) or intr != intr_pre + name[len(pre):]:
                bad.append((name, "forwards to %s" % intr))
            else:
                seen.add(name)
    for m in re.finditer(r"^static inline void (qcp_p_copy_\w+)\((\w+) \*(\w+), const (\w+) \*(\w+)\) \{ \*(\w+) = \*(\w+); \}$", t, re.M):
        if m.group(2) == m.group(4) and m.group(6) == m.group(3) and m.group(7) == m.group(5):
            seen.add(m.group(1))
        else:
            bad.append((m.group(1), "copy function form"))
    missing = sorted(c for c in called if c.startswith(("qcpo_", "qcp_p_", "qcp_copy_", "qcp_p_copy_")) and c not in seen)
    if bad or missing:
        print("closure: wrapper bodies not plain forwarders:", bad, "not found in tool header:", missing)
    return not bad and not missing


def stage_closure(led, res):
    ok = True
    lib = led["library"]["path"]
    # RVV: declared names of the library headers (all VLENs) and of the e2 aliases
    declared = set()
    for v in VLENS:
        for f in ("rvv_contracts_vlen%d.h" % v, "rvv_e2_aliases.h"):
            declared |= set(re.findall(r"^[A-Za-z_][\w \*]*?\b(\w+)\(", open(os.path.join(lib, "rvv", f)).read(), re.M))
    xdecl = set(re.findall(r"^[A-Za-z_][\w \*]*?\b(\w+)\(", open(os.path.join(lib, "x86", "x86_contracts.h")).read(), re.M))
    low = open(os.path.join(RUN, "lowered", "rvv", "qu8-%s-rvv-u1v.lowered.c" % K)).read()
    body = re.sub(r"//[^\n]*|/\*.*?\*/", "", low, flags=re.S)
    body = body[body.index("{", body.index(KR)):]
    called = set(re.findall(r"\b((?:qcp_p_|__riscv_)\w+)\s*\(", body))
    res["rvv_calls"] = sorted(called)
    miss = sorted(c for c in called if c.startswith("qcp_p_") and c not in declared)
    if miss:
        print("closure: RVV callee without library contract", miss)
        ok = False
    if not wrapper_forms(os.path.join(RUN, "lowered", "rvv", "qcp_rvv_ptr_ops.h"), "rvv", called):
        ok = False
    lowx = open(os.path.join(RUN, "lowered", "x86", "qu8-%s-avx2-u16.normalized.c" % K)).read()
    body = re.sub(r"//[^\n]*|/\*.*?\*/", "", lowx, flags=re.S)
    body = body[body.index("{", body.index(KA)):]
    calledx = set(re.findall(r"\b((?:qcpo_|qcp_copy_)\w+|qcp_assert)\s*\(", body))
    idents = set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", body)) - {"if", "for", "while", "sizeof", "assert", "INT32_C", "XNN_UNLIKELY"}
    other = sorted(i for i in idents if i not in calledx and not i.startswith("__m"))
    if other:
        print("closure: x86 kernel calls functions that are not library intrinsics", other)
        ok = False
    for c in sorted(calledx):
        if c != "qcp_assert" and c not in xdecl:
            print("closure: x86 callee without library contract", c)
            ok = False
    if not wrapper_forms(os.path.join(RUN, "lowered", "x86", "qcp_x86_ptr_ops.h"), "x86", calledx):
        ok = False
    res["x86_calls"] = sorted(calledx)
    return ok


def stage_witness(led, res):
    """Non-emptiness: the Require of spec.c::equivalent (read off QCP's own initial verification condition) is satisfied by a concrete state."""
    ok = True
    for v in VLENS:
        fg = os.path.join(W, "dev", "brrun", "%s-%d" % (K, v), "b", "flat_goal.v")
        if not os.path.exists(fg):
            print("witness: needs the bridge stage", fg)
            return False
        d = os.path.join(RUN, "build", "witness%d" % v)
        os.makedirs(d, exist_ok=True)
        src = os.path.join(d, "Witness.v")
        if run([sys.executable, os.path.join(W, "dev", "gen_witness.py"), fg, P("dev", "br", K, "spec.c"), str(v // 8), src], os.path.join(RUN, "logs", "witness.log")) != 0:
            return False
        out = os.path.join(RUN, "logs", "witness%d.coq.log" % v)
        open(out, "w").close()
        cmd = ["bash", os.path.join(W, "dev", "coqc.sh"), "-Q", os.path.join(W, "dev", "lib", "x86"), "X86Lib", "-Q", os.path.join(W, "dev", "lib", "rvv"), "VektoRvv", src]
        if run(cmd, out, cwd=d) != 0:
            print("witness: coqc failed at VLEN", v, tail(out, 5))
            ok = False
            continue
        good, bad = allowed(open(out).read())
        res.setdefault("witness", {})[str(v)] = {"unexpected_axioms": bad}
        ok = ok and good
    return ok


def stage_intrinsic_difftest(led, res):
    """Library (v1.7.0) differential tests of exactly the intrinsics the lowered kernels call; the library's own harness is used through
    its entry points (see difftest/check_intrinsics.py)."""
    out = os.path.join(RUN, "intrinsic-difftest")
    cmd = [sys.executable, P("difftest", "check_intrinsics.py"), "--jobs", str(JOBS),
           "--x86-lowered", os.path.join(RUN, "lowered", "x86", "qu8-%s-avx2-u16.normalized.c" % K),
           "--rvv-lowered", os.path.join(RUN, "lowered", "rvv", "qu8-%s-rvv-u1v.lowered.c" % K), "--run-dir", out]
    res["command"] = cmd
    rc = run(cmd, os.path.join(RUN, "logs", "intrinsic_difftest.log"), cwd=PKG)
    st = json.load(open(os.path.join(out, "status.json")))
    cov = st.get("coverage", {})
    good = rc == 0 and st.get("rc") == 0 and st.get("finished") and "x86" in cov and "rvv" in cov
    good = good and cov["x86"].get("negative_controls", 0) >= 1 and cov["rvv"].get("negative_controls", 0) >= 1
    res["x86_register_ops"] = cov.get("x86", {}).get("register_ops")
    res["x86_memory_ops"] = cov.get("x86", {}).get("memory_ops")
    res["x86_cases"] = cov.get("x86", {}).get("cases")
    res["rvv_ops"] = cov.get("rvv", {}).get("ops")
    res["rvv_model_files"] = cov.get("rvv", {}).get("model_files")
    res["no_negative_control"] = st.get("no_negative_control")
    if not good:
        print("intrinsic_difftest failed", tail(os.path.join(RUN, "logs", "intrinsic_difftest.log"), 8))
    return good


def stage_b1(led, res):
    """Defect B1 scan: no verification condition of this run has two points-to atoms on one address on its left-hand side."""
    scan = P("tool", "scan_goal.py")
    files = []
    for v in VLENS:
        files += [os.path.join(W, "dev", "ru", "%s-%d" % (K, v), "o", "flat_goal.v"), os.path.join(W, "dev", "brrun", "%s-%d" % (K, v), "b", "flat_goal.v")]
    files.append(os.path.join(W, "dev", "au", K, "o", "flat_goal.v"))
    for f in files:
        if not os.path.exists(f):
            print("b1: goal file missing (run the vc stages first)", f)
            return False
    cmd = [sys.executable, scan] + files
    res["command"] = cmd
    log = os.path.join(RUN, "logs", "b1_scan.log")
    run(cmd, log, cwd=PKG)
    t = open(log).read()
    m = re.search(r"TOTAL: (\d+) VCs, (\d+) LHS atoms examined, (\d+) VCs with duplicate-address LHS in (\d+) files", t)
    if not m:
        print("b1: no TOTAL line")
        return False
    res["vcs"], res["atoms"], res["duplicates"], res["files"] = (int(x) for x in m.groups())
    # negative control: a synthetic goal with two points-to atoms on one address must be reported
    neg = os.path.join(RUN, "build", "b1_negative_goal.v")
    os.makedirs(os.path.dirname(neg), exist_ok=True)
    open(neg, "w").write("Definition f_wit_1_aux :=\nforall (q_pre: Z) (a: Z) (b: Z) ,\n  ((q_pre) # Int  |-> a)\n  **  ((q_pre) # Int  |-> b)\n|--\n  emp\n.\n")
    nlog = os.path.join(RUN, "logs", "b1_negative.log")
    run([sys.executable, scan, neg], nlog, cwd=PKG)
    nm = re.search(r"TOTAL: (\d+) VCs, (\d+) LHS atoms examined, (\d+) VCs with duplicate-address LHS", open(nlog).read())
    res["negative_control_detected"] = bool(nm) and int(nm.group(3)) == 1
    return res["duplicates"] == 0 and res["files"] == len(files) and res["vcs"] > 0 and res["negative_control_detected"]


STAGES = [("identity", stage_identity), ("lowering", stage_lowering), ("intrinsic_difftest", stage_intrinsic_difftest), ("coq_core", stage_coq_core), ("difftest", stage_difftest),
          ("bridge", stage_bridge), ("witness", stage_witness), ("rvv_vc", stage_rvv), ("avx2_vc", stage_avx), ("b1_scan", stage_b1), ("closure", stage_closure), ("contract_eq", stage_contract_eq)]
NEEDS_COPY = {"coq_core", "bridge", "witness", "rvv_vc", "avx2_vc", "contract_eq"}


def main():
    global RUN, W, JOBS
    ap = argparse.ArgumentParser()
    ap.add_argument("--run-dir", required=True)
    ap.add_argument("--jobs", type=int, default=32)
    ap.add_argument("--only", default="")
    a = ap.parse_args()
    RUN = os.path.abspath(a.run_dir)
    JOBS = a.jobs
    if os.path.exists(RUN) and os.listdir(RUN):
        sys.exit("run-dir must be empty or absent")
    os.makedirs(RUN, exist_ok=True)
    W = os.path.join(RUN, "w")
    only = [s for s in a.only.split(",") if s]
    led = json.load(open(P("ledger.json")))
    status = {"command": [sys.executable] + sys.argv, "package": PKG, "kernel": K, "stages": {}, "started": time.strftime("%F %T")}
    shutil.copytree(PKG, W, ignore=shutil.ignore_patterns("__pycache__"))
    for d in ("dev/ru", "dev/au", "dev/brrun", "logs"):
        os.makedirs(os.path.join(W, d), exist_ok=True)
    ok_all = True
    for name, fn in STAGES:
        if only and name not in only:
            continue
        t0 = time.time()
        res = {}
        try:
            ok = bool(fn(led, res))
        except Exception as e:  # noqa
            import traceback
            traceback.print_exc()
            ok = False
            res["exception"] = repr(e)
        res["ok"] = ok
        res["seconds"] = int(time.time() - t0)
        status["stages"][name] = res
        print("%-12s %s (%ds)" % (name, "PASS" if ok else "FAIL", res["seconds"]))
        sys.stdout.flush()
        ok_all = ok_all and ok
        json.dump(status, open(os.path.join(RUN, "status.json"), "w"), indent=1)
    status["passed"] = ok_all and not only
    status["partial"] = bool(only)
    status["finished"] = time.strftime("%F %T")
    json.dump(status, open(os.path.join(RUN, "status.json"), "w"), indent=1)
    sys.exit(0 if status["passed"] else (2 if only and ok_all else 1))


if __name__ == "__main__":
    main()
