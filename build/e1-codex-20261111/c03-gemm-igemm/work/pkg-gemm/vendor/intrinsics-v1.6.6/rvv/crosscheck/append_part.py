import sys
base, part = sys.argv[1], sys.argv[2]
s = open(base).read()
marker = '(* ------------------------------------------------------------------ generic list helpers *)'
if marker in s:
    s = s[:s.index(marker)].rstrip() + '\n'
s += open(part).read()
open(base, 'w').write(s)
