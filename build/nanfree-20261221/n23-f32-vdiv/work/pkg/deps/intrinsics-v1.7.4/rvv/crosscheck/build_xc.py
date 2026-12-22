#!/usr/bin/env python3
"""Build and audit one cross-check directory (called by the workers and by lib/check.py).

usage: build_xc.py <xcdir> <libdir> <run-dir> [--allow <allowlist>]

<xcdir>/BUILD.json = {
   "package": "W22",
   "sources": [ {"copy": "pkg/RvvLanes.v", "original": "<repo-relative path under build/e2e3-workers-20261106/>", "sha256": "..."} ... ],
   "logical": [ ["pkg", "CvtLanes"] ],            # -Q dir logical-name for the verbatim package copies
   "order":   ["pkg/LaneBase.v", ...],            # compile order of the verbatim copies
   "xc":      ["XC_W22.v", ...]                   # cross-check files (compiled with -Q <libdir> VektoRvv, after the lib)
}
Checks: every verbatim copy is byte-identical to its original (sha256 recorded in BUILD.json AND recomputed from the original);
compiles everything in a copy under <run-dir>; Print Assumptions of every `xc_*` Lemma/Theorem/Example against the allowlist
(Axiom / Admitted / Parameter text in xc files is rejected).  Prints a JSON summary; exit 0 iff clean.
"""
import hashlib, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
COQC = os.path.join(HERE, '..', '..', '..', 'tools', 'coqc.py')
BASE = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def load_allow(path):
    allow = set()
    for line in open(path):
        line = line.split('#')[0].strip()
        if line:
            allow.add(line.split()[0])
    return allow


def main():
    xc, lib, run = [os.path.abspath(a) for a in sys.argv[1:4]]
    allow = load_allow(sys.argv[5]) if len(sys.argv) > 5 and sys.argv[4] == '--allow' else None
    b = json.load(open(os.path.join(xc, 'BUILD.json')))
    errors, summary = [], dict(package=b['package'])
    for s in b['sources']:
        cp = os.path.join(xc, s['copy'])
        orig = BASE + s['original']
        if sha(cp) != s['sha256']:
            errors.append('%s differs from recorded sha256' % s['copy'])
        if not os.path.exists(orig):
            errors.append('original missing: %s' % s['original'])
        elif sha(orig) != s['sha256']:
            errors.append('original %s changed (sha256 mismatch)' % s['original'])
    work = os.path.join(run, 'xc_' + b['package'])
    if os.path.exists(work):
        shutil.rmtree(work)
    shutil.copytree(xc, work)
    flags = []
    for d, name in b['logical']:
        flags += ['-Q', os.path.join(work, d), name]
    flags += ['-Q', lib, 'VektoRvv']

    def coq(f, extra=()):
        r = subprocess.run(['python3', '-I', COQC] + flags + list(extra) + [f], cwd=work, capture_output=True, text=True, timeout=7200)
        return r.returncode, r.stdout, r.stderr[-1500:]
    for f in b['order']:
        rc, o, e = coq(os.path.join(work, f))
        if rc:
            errors.append('coqc %s: %s' % (f, e))
    thms = {}
    for f in b['xc']:
        txt = open(os.path.join(work, f)).read()
        if re.search(r'^\s*(Axiom|Parameter|Admitted|Hypothesis|Variable)\b', txt, re.M) or 'admit.' in txt:
            errors.append('%s: forbidden Axiom/Parameter/Admitted' % f)
        rc, o, e = coq(os.path.join(work, f))
        if rc:
            errors.append('coqc %s: %s' % (f, e))
            continue
        names = re.findall(r'^(?:Lemma|Theorem|Example|Corollary)\s+(xc_\w+)', txt, re.M)
        thms[f] = names
        # Print Assumptions for each
        mod = os.path.splitext(f)[0]
        pa = os.path.join(work, 'PA_' + f)
        open(pa, 'w').write('From Coq Require Import ZArith.\nRequire Import %s.\n' % mod + ''.join('Print Assumptions %s.\n' % n for n in names))
        rc, o, e = coq(pa)
        if rc:
            errors.append('Print Assumptions %s: %s' % (f, e))
            continue
        seen = set()
        for line in o.splitlines():
            m = re.match(r'^(\S+)\s*:', line)
            if m and not line.startswith('Axioms'):
                seen.add(m.group(1))
        blocks = o.count('Axioms:') + o.count('Closed under the global context')
        if blocks != len(names):
            errors.append('%s: %d Print Assumptions blocks for %d lemmas' % (f, blocks, len(names)))
        if allow is not None:
            bad = sorted(seen - allow)
            if bad:
                errors.append('%s: axioms outside the allowlist: %s' % (f, bad))
        summary.setdefault('axioms', []).extend(sorted(seen))
    summary['lemmas'] = {f: len(n) for f, n in thms.items()}
    summary['axioms'] = sorted(set(summary.get('axioms', [])))
    summary['errors'] = errors
    print(json.dumps(summary))
    sys.exit(1 if errors else 0)


main()
