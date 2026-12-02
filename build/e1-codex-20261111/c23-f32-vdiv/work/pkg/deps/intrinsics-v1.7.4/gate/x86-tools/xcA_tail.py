import sys
t = open(sys.argv[1]).read()
k = sys.argv[2] if len(sys.argv) > 2 else '] ='
i = t.rindex(k) if len(sys.argv) <= 4 else t.index(k)
n = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
print(t[i:i + n])
