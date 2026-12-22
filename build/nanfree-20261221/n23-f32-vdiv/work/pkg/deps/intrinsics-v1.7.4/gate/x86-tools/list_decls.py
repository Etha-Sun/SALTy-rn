import sys
sys.path.insert(0, '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w30-intr-x86/work/tools')
from common import *
allnames = collections.defaultdict(list)
for k, (root, files, _) in PKGS.items():
    for f in files:
        ds = parse_decls(read(B + root + '/' + f))
        print(k, f, len(ds))
        for d in ds:
            allnames[d['name']].append(k)
print()
for n in sorted(allnames):
    print(n, ' '.join(allnames[n]))
