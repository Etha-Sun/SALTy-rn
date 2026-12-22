import sys, re
t = open(sys.argv[1]).read()
t = t[t.index('======'):]
t = re.sub(r'\s+', ' ', t[6:])
parts = t.split(' = ')
print(len(parts))
# split by top-level: find the middle " = " of the goal: use the structure @eq Z L R
m = re.search(r'@eq Z \((.*)$', t)
s = m.group(1)
# balanced split of two args
d = 0; args = []; cur = ''
i = 0
s = '(' + s
toks = []
depth = 0; start = None
for i, ch in enumerate(s):
    if ch == '(':
        if depth == 0: start = i
        depth += 1
    elif ch == ')':
        depth -= 1
        if depth == 0: toks.append(s[start:i + 1])
    if len(toks) == 2: break
a, b = toks
print(len(a), len(b), a == b)
for i, (x, y) in enumerate(zip(a, b)):
    if x != y:
        print(i, a[max(0, i - 200):i + 200]); print(b[max(0, i - 200):i + 200]); break
