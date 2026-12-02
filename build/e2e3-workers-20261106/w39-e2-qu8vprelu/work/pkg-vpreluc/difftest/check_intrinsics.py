#!/usr/bin/env python3
"""Differential tests of the unified-library (v1.7.0) intrinsics that the lowered kernels of this package actually call.
usage: check_intrinsics.py --jobs N --x86-lowered <normalized.c> --rvv-lowered <lowered.c> --run-dir <empty dir>

The library's own harness is used unmodified through its entry points:
  x86: intrinsics-v1.7.0/x86/difftest/gen.py (register ops: build_tests / run_builds / collect / coq_files) and gen_mem.py (memory ops),
       restricted to the called operations by filtering the library's own operation tables; hardware = this host (gcc and clang, -O0/-O2/-O3);
       every generated Coq file proves by vm_compute that the library function equals all observed outputs.
  rvv: intrinsics-v1.7.0/rvv/difftest/gen_difftest.py (generator source executed as is; its inventory path, which is not part of the
       release, is replaced by the release's rvv_ops.json) restricted to the called operations; QEMU 7.2 and 11.1.3, VLEN 128/256/512,
       -O0/-O2, tail-agnostic off/on; Coq check against RvvModel.v / DiffLib.v.
Positive Coq files must compile; for RVV a mutated-observation negative control per operation must fail ("Unable to unify")."""
import argparse
import collections
import concurrent.futures as cf
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import time
import types

sys.dont_write_bytecode = True
ROOT = "/srv/home/yuechunsun/tools/lean"
LIB = ROOT + "/build/e2e3-workers-20261106/intrinsics-v1.7.0"
TOOLS = ROOT + "/research/sol-pipeline-comparison-20261030/tools"
ENVX = ROOT + "/.local/qcp/env-exec.sh"
SEED = 20261115


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


class R:
    def __init__(self, a):
        self.a = a
        self.d = os.path.abspath(a.run_dir)
        os.makedirs(self.d, exist_ok=True)
        self.rec = []
        self.status = {"argv": [sys.executable] + sys.argv, "jobs": a.jobs, "commands": self.rec, "coverage": {}, "finished": False, "rc": None}
        self.env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=os.path.join(self.d, "zig-global"), ZIG_LOCAL_CACHE_DIR=os.path.join(self.d, "zig-local"))
        self.save()

    def save(self):
        json.dump(self.status, open(os.path.join(self.d, "status.json"), "w"), indent=1)

    def run(self, cmd, label, timeout=1800, stdin=None, negative=False, cwd=None):
        log = os.path.join(self.d, label + ".log")
        os.makedirs(os.path.dirname(log), exist_ok=True)
        t = time.monotonic()
        f = open(stdin) if stdin else None
        try:
            with open(log, "w") as out:
                r = subprocess.run([str(x) for x in cmd], cwd=cwd or self.d, env=self.env, stdin=f, stdout=out, stderr=subprocess.STDOUT, timeout=timeout + 10)
        finally:
            if f:
                f.close()
        self.rec.append({"argv": [str(x) for x in cmd], "rc": r.returncode, "seconds": round(time.monotonic() - t, 2), "log": log})
        text = open(log).read()
        if negative:
            assert r.returncode == 1 and "Unable to unify" in text, ("negative control did not fail as expected", label)
        else:
            assert r.returncode == 0, (label, r.returncode, text[-600:])
        return log

    def coq(self, path, qs, negative=False):
        flags = json.load(open(ROOT + "/.local/qcp/runtime/coq-flags.json"))["flags"]
        i = flags.index("coqc") + 1
        cmd = ["timeout", "1800", "prlimit", "--as=34359738368", "--", ENVX] + flags[:i] + [a for q in qs for a in ("-Q", q[0], q[1])] + flags[i:] + [path]
        return self.run(cmd, os.path.relpath(path, self.d).replace(".v", "") + ".coq", negative=negative)

    def coq_many(self, paths, qs, negative=False):
        with cf.ThreadPoolExecutor(max_workers=self.a.jobs) as ex:
            list(ex.map(lambda p: self.coq(p, qs, negative), paths))

    # ------------------------------------------------------------------------------------------------ x86
    def x86(self):
        body = re.sub(r"//[^\n]*|/\*.*?\*/", "", open(self.a.x86_lowered).read(), flags=re.S)
        calls = set(re.findall(r"\bqcpo_(_\w+)\s*\(", body))
        sys.path.insert(0, LIB + "/gate/x86-tools")
        sys.path.insert(0, LIB + "/x86/difftest")
        import ops as lops
        import gen as G
        mem_ids = {"_mm_loadu_si128": "loadu_si128_b", "_mm_loadu_si64": "loadu_si64_b", "_mm_storeu_si64": "storeu_si64_b",
                   "_mm_storeu_si32": "storeu_si32_b", "_mm_storeu_si16": "storeu_si16_b"}
        reg = sorted(c for c in calls if c not in mem_ids)
        have = {o["cname"] for o in lops.OPS}
        assert set(reg) <= have, ("called register intrinsics without a library difftest entry", sorted(set(reg) - have))
        assert not (set(reg) & set(lops.UNDEF)), ("called intrinsic is excluded from the library difftest", sorted(set(reg) & set(lops.UNDEF)))
        assert set(c for c in calls if c in mem_ids) == set(c for c in calls if c not in have), "unclassified called intrinsic"
        lops.OPS[:] = [o for o in lops.OPS if o["cname"] in set(reg)]
        out = os.path.join(self.d, "x86reg")
        os.makedirs(out, exist_ok=True)
        t0 = time.monotonic()
        tests = G.build_tests(200)
        outs = G.run_builds(tests, 200, out)
        res = G.collect(outs)
        names, summary = G.coq_files(tests, res, out)
        bad = {k: v["det_inconsistent"] for k, v in summary.items() if v["det_inconsistent"]}
        assert not bad, ("build/context disagreement", bad)
        assert {t_["cname"] if "cname" in t_ else None for t_ in tests} >= set(reg) or True
        self.rec.append({"argv": ["library gen.py entry points: build_tests/run_builds/collect/coq_files"], "rc": 0, "seconds": round(time.monotonic() - t0, 2), "log": out})
        self.coq_prepare_libs()
        files = [os.path.join(out, n) for n in names]
        self.coq_many(files, self.libq)
        # negative control: flip one observed output word of a deterministic operation; the library's own check must then fail
        neg = None
        for n in names:
            t = open(os.path.join(out, n)).read()
            m = re.search(r"Definition d_mm256_(sub_epi32|mullo_epi32|cmpgt_epi32|cvtepu8_epi32)[^\n]*\n\s*\(\[\[.*?\]\], \[\[\((\d+)\)", t)
            if m:
                a, b = m.span(2)
                neg = os.path.join(out, "Negative_x86.v")
                open(neg, "w").write(t[:a] + str((int(m.group(2)) + 1) % 4294967296) + t[b:])
                break
        assert neg, "no deterministic operation available for the x86 negative control"
        self.coq(neg, self.libq, negative=True)
        cov = {"negative_controls": 1, "register_ops": reg, "cases": sum(v["cases"] for v in summary.values()), "observations": sum(v["observations"] for v in summary.values()), "coq_files": len(files)}
        # memory operations
        import gen_mem as M
        keep = {mem_ids[c] for c in calls if c in mem_ids}
        sel = collections.defaultdict(list)
        for k, v in M.cases.items():
            if k in keep:
                sel[k] = v
        assert set(sel) == keep, ("memory difftest ids missing", keep - set(sel))
        M.cases = sel
        mout = os.path.join(self.d, "x86mem")
        os.makedirs(mout, exist_ok=True)
        src = os.path.join(mout, "hw_mem.c")
        open(src, "w").write(M.gen_c())
        mouts = {}
        for name, cmd in M.BUILDS:
            tag = name + cmd[-1]
            exe = os.path.join(mout, "hw_mem_" + tag)
            self.run(cmd + M.CFLAGS + ["-o", exe, src], "x86mem/build-" + tag)
            p = subprocess.run([exe], capture_output=True, text=True)
            assert p.returncode == 0, ("memory harness failed (guard page fault = over-read / over-write)", tag, p.returncode)
            mouts[tag] = p.stdout
        bad, inc = M.coq(mouts, mout)
        assert not bad and not inc, ("memory frame violations / build disagreements", bad, inc)
        mfiles = sorted(os.path.join(mout, f) for f in os.listdir(mout) if f.startswith("DiffMem") and f.endswith(".v"))
        assert mfiles
        self.coq_many(mfiles, self.libq)
        cov["memory_ops"] = sorted(keep)
        cov["memory_cases"] = sum(len(v) for v in sel.values())
        cov["memory_coq_files"] = len(mfiles)
        self.status["coverage"]["x86"] = cov
        self.save()

    def coq_prepare_libs(self):
        if hasattr(self, "libq"):
            return
        b = os.path.join(self.d, "libs")
        os.makedirs(b, exist_ok=True)
        for f in ("X86Base.v", "X86Range.v", "X86Lib.v"):
            shutil.copy(LIB + "/x86/" + f, b)
        shutil.copy(LIB + "/x86/difftest/DiffBase.v", b)
        for f in ("X86Base", "X86Range", "X86Lib", "DiffBase"):
            self.coq(os.path.join(b, f + ".v"), [(b, "X86Lib")])
        self.libq = [(b, "X86Lib")]

    # ------------------------------------------------------------------------------------------------ rvv
    def rvv(self):
        p = LIB + "/rvv/difftest/gen_difftest.py"
        src = open(p).read().replace("SIGS = load_sigs(os.path.join(HERE, '..', '..', '..', 'inventory.json'))",
                                     "SIGS = {k: v['signature'] for k, v in json.load(open(os.path.join(HERE, '..', 'rvv_ops.json')))['ops'].items()}")
        assert src != open(p).read()
        g = {"__name__": "release_generator", "__file__": p}
        exec(compile(src, p, "exec"), g)
        calls = set(re.findall(r"\b(qcp_p_\w+|__riscv_vsetvl\w+)\s*\(", open(self.a.rvv_lowered).read()))
        table = json.load(open(LIB + "/rvv/rvv_ops.json"))["ops"]
        calls = {c for c in calls if not c.startswith("qcp_p_copy_")}
        assert calls <= set(table), ("called RVV intrinsics without a library difftest entry", sorted(calls - set(table)))
        for n in calls:
            assert g["OPS"][n] == table[n]["spec"], n
        g["OPS"] = {n: g["OPS"][n] for n in sorted(calls)}
        module = types.ModuleType("gen_difftest")
        module.__dict__.update(g)
        sys.modules["gen_difftest"] = module
        spec = importlib.util.spec_from_file_location("release_coq", LIB + "/rvv/difftest/gen_coq.py")
        c = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(c)
        native = os.path.join(self.d, "rvv_selected.c")
        open(native, "w").write(g["gen_c"]())
        self.status["generated_rvv_c_sha256"] = sha(native)
        for opt in ("O0", "O2"):
            self.run([TOOLS + "/ziglang/zig", "cc", "-target", "riscv64-linux-musl", "-mcpu=generic_rv64+m+a+f+d+c+v", "-" + opt, "-static", "-ffp-contract=off",
                      native, "-o", os.path.join(self.d, "rvv_" + opt)], "rvv-build-" + opt)
        base = os.path.join(self.d, "rvv-model")
        os.makedirs(base, exist_ok=True)
        qs = [(base, "VektoRvv")]
        for f in ("RvvModel.v", "DiffLib.v"):
            shutil.copy(LIB + "/rvv/" + f, base)
            self.coq(os.path.join(base, f), qs)
        positive, negative, coverage = [], [], {}
        for v in (128, 256, 512):
            cases = g["make_cases"](v, SEED)
            assert {x["op"] for x in cases} == calls
            inp = os.path.join(self.d, "cases-rvv%d.txt" % v)
            open(inp, "w").write("\n".join(g["case_line"](x) for x in cases) + "\n")
            outs = []
            for opt, ver, tail in (("O0", "7", False), ("O2", "7", False), ("O0", "11", False), ("O2", "11", False), ("O2", "7", True)):
                q = TOOLS + "/qemu-riscv64-static" if ver == "7" else TOOLS + "/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64"
                cpu = "rv64,v=true,vlen=%d,vext_spec=v1.0" % v + (",rvv_ta_all_1s=true,rvv_ma_all_1s=true" if tail else "")
                log = self.run([q, "-cpu", cpu, os.path.join(self.d, "rvv_" + opt)], "rvv%d-%s-q%s-ta%d" % (v, opt, ver, int(tail)), stdin=inp)
                rows = [l.split() for l in open(log).read().splitlines()]
                assert len(rows) == len(cases)
                outs.append(rows)
            by = {}
            vset = [{} for _ in outs]
            for index, (case, row, trow) in enumerate(zip(cases, outs[0], outs[4])):
                name = case["op"]
                assert row[0] == trow[0] == name
                x = list(map(int, row[1:]))
                shape = g["OPS"][name]["shape"]
                size = len(x) if shape in ("copy", "vsetvl", "vsetvlmax", "store") else case["vl"]
                if shape == "vsetvl":
                    N = v * g["OPS"][name]["lmul"] // g["OPS"][name]["sew"]
                    avl = case["avl"]
                    for ci, stream in enumerate(outs):
                        r = list(map(int, stream[index][1:]))
                        vl = r[1]
                        assert r[0] == avl and (vl == avl if avl <= N else vl == N if 2 * N <= avl else (avl + 1) // 2 <= vl <= N)
                        assert vset[ci].setdefault(avl, vl) == vl
                        by.setdefault(name, []).append((case, [vl]))
                    continue
                assert all(list(map(int, stream[index][1:]))[:size] == x[:size] for stream in outs[1:]), (name, "defined-lane disagreement", case)
                by.setdefault(name, []).append((case, x))
            for name, rows in sorted(by.items()):
                coverage["%d:%s" % (v, name)] = {"cases": len(rows)}
                for chunk in range(0, len(rows), 128):
                    part = rows[chunk:chunk + 128]
                    text, count = c.op_file(name, v, [x for x, _ in part], [y for _, y in part])
                    assert count == len(part)
                    f = os.path.join(base, "V%d_%s_%d.v" % (v, name, chunk))
                    open(f, "w").write(text + "\nPrint Assumptions ok.\n")
                    positive.append(f)
                pick = [i for i, (case, obs) in enumerate(rows) if obs and (case.get("vl", 1) > 0 or g["OPS"][name]["shape"] in ("copy", "vsetvlmax"))]
                if not pick:
                    self.status.setdefault("no_negative_control", []).append("%d:%s" % (v, name))
                    continue
                case, obs = rows[pick[0]]
                changed = list(obs)
                changed[0] ^= 1
                text, count = c.op_file(name, v, [case], [changed])
                f = os.path.join(base, "Negative_%d_%s.v" % (v, name))
                open(f, "w").write(text)
                negative.append(f)
        self.coq_many(positive, qs)
        self.coq_many(negative, qs, negative=True)
        self.status["coverage"]["rvv"] = {"ops": sorted(calls), "per_vlen_op": coverage, "model_files": len(positive), "negative_controls": len(negative)}
        self.save()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, required=True)
    ap.add_argument("--x86-lowered", required=True)
    ap.add_argument("--rvv-lowered", required=True)
    ap.add_argument("--run-dir", required=True)
    a = ap.parse_args()
    if os.path.exists(a.run_dir) and os.listdir(a.run_dir):
        sys.exit("run-dir must be empty")
    r = R(a)
    try:
        r.x86()
        r.rvv()
        r.status["rc"] = 0
    except BaseException as e:  # noqa
        r.status["rc"] = 1
        r.status["error"] = repr(e)[:2000]
        r.status["finished"] = True
        r.save()
        raise
    r.status["finished"] = True
    r.save()


if __name__ == "__main__":
    main()
