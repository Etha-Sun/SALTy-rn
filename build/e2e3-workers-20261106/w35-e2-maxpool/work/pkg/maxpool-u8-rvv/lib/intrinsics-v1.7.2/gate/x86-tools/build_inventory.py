"""Phase-1 inventory of the x86 contracts of the 12 approved packages that use x86 (read-only).
Writes inventory.json (contracts, Coq definitions, files with sha256).  Difftest coverage is added by cover.py."""
import sys, json
sys.path.insert(0, '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w30-intr-x86/work/tools')
from common import *
from coqdefs import *

STOP = set('''Require Ensure With emp store pointer_offset Zlength app sizeof Znth sublist exists forall
UIntArray FloatArray IntArray CharArray UCharArray UInt64Array full undef_full missing_i seg undef_seg undef_missing_i
sizeof int char unsigned float long short pre qcp_r s imm replace_Znth repeat length'''.split())

inv = {'packages': {}, 'functions': {}}
for pk, (root, files, coqdirs) in PKGS.items():
    R = B + root + '/'
    # collect Coq files
    cfiles = []
    for d in coqdirs:
        for dp, ds, fs in os.walk(R + d):
            ds[:] = [x for x in ds if x not in ('logs',)]
            for f in sorted(fs):
                p = os.path.join(dp, f)
                if f.endswith('.v') and os.path.getsize(p) < 400000 and 'Diff' not in f and 'Neon' not in f and 'neon' not in dp:
                    cfiles.append(p)
    cdefs = {}
    for p in cfiles:
        for n, bs in defs_in_file(p).items():
            cdefs.setdefault(n, []).append((os.path.relpath(p, R), bs[0]))
    inv['packages'][pk] = dict(root=root, contract_files=[dict(path=f, sha256=sha(open(R + f, 'rb').read())) for f in files],
                               coq_files=[dict(path=os.path.relpath(p, R), sha256=sha(open(p, 'rb').read())) for p in cfiles])
    for f in files:
        text = read(R + f)
        for d in parse_decls(text):
            name = d['name']
            idents = set(re.findall(r'\b([A-Za-z_][\w\']*)\b', d['spec'])) - STOP
            named = sorted(i for i in idents if i in cdefs)
            # transitive closure inside the package's Coq files
            seen = {}
            todo = list(named)
            while todo:
                n = todo.pop()
                if n in seen: continue
                fp, body = cdefs[n][0]
                seen[n] = dict(file=fp, text=body)
                for i in set(re.findall(r'\b([A-Za-z_][\w\']*)\b', body)):
                    if i in cdefs and i not in seen and i != n:
                        todo.append(i)
            ent = inv['functions'].setdefault(name, {})
            ent[pk + ('' if len(files) == 1 else ':' + f)] = dict(
                file=f, head=d['head'], params=d['params'], contract=d['spec'], named=named, defs=seen)
json.dump(inv, open('inventory.json', 'w'), indent=1, ensure_ascii=False)
print(len(inv['functions']), 'functions')
for pk, v in inv['packages'].items():
    print(pk, len(v['coq_files']), 'coq files')
