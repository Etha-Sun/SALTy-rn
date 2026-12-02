import re, sys
t = open(sys.argv[1]).read().split('== ')[1:]
secs = {s.split('\n', 1)[0]: s.split('\n', 1)[1] for s in t}
vals = list(secs.values())
print(len(secs), 'sections; all identical:', all(v == vals[0] for v in vals))
body = vals[0].splitlines()
for key in sys.argv[2:]:
    for l in body:
        if key in l:
            print(l)
