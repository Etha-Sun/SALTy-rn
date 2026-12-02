import re
ex = re.compile(r'proof/coq/|/shard_|run-final7|/hand/|/difftest/(run|final|smoke)|shim-probe|/chunks/|proof/lib/shim|dt\.v|proof/bridge/Lanes/Diff|/fin_|/neon/|NeonModel|neon')
out = []
for l in open('logs/lsx_raw.txt'):
    if l.startswith('==') or not ex.search(l):
        out.append(l)
open('logs/lsx.txt', 'w').write(''.join(out))
print(len(out))
