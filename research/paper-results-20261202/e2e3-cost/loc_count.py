#!/usr/bin/env python3
"""LOC counting for proof packages (read-only).  usage: loc_count.py <pkgdir>  -> JSON
Rule (documented in README.md):
 all .v files under the package, excluding vendored libraries (any path component 'lib', 'tools*', 'tool', 'shim',
 'dev', 'logs', 'scratch', or a name starting 'intrinsics-v', 'baseline-').
 generated  = QCP-emitted files by name: *_goal.v, *_goal_check.v, *_proof_auto.v, *_strategy_goal*.v, Structs.v
 unit_manual = *_proof_manual.v (QCP template that the agent fills; contains QCP preamble, so an upper bound)
 hand = every other .v file (agent-written lemma theories, tactics, bridge/witness/spec)
 Lines counted = non-blank lines (comments included)."""
import os,re,sys,json
SKIP={'lib','tool','shim','dev','logs','scratch','__pycache__','.git','tools-vendor','tools-cfg'}
def skip_dir(d): return d in SKIP or d.startswith('tools') or d.startswith('intrinsics-v') or d.startswith('baseline-')
GEN=re.compile(r'(_goal\.v|_goal_check\.v|_proof_auto\.v|_strategy_goal.*\.v|^Structs\.v)$')
def nb(p):
    try:return sum(1 for l in open(p,errors='replace') if l.strip())
    except Exception:return 0
def count(pkg):
    r=dict(hand=0,unit_manual=0,generated=0,hand_files=0,target_c=[])
    for root,ds,fs in os.walk(pkg):
        ds[:]=[d for d in ds if not skip_dir(d)]
        for f in fs:
            p=os.path.join(root,f)
            if f.endswith('.v'):
                n=nb(p)
                if f.endswith('_proof_manual.v'):r['unit_manual']+=n
                elif GEN.search(f):r['generated']+=n
                else:r['hand']+=n;r['hand_files']+=1
    return r
if __name__=='__main__':
    print(json.dumps(count(sys.argv[1])))
