import re, sys, time
f, rx, mx = sys.argv[1], sys.argv[2], int(sys.argv[3])
t = 0
while t < mx:
    try:
        if re.search(rx, open(f).read()):
            print('found after', t, 's')
            sys.exit(0)
    except FileNotFoundError:
        pass
    time.sleep(10)
    t += 10
print('not found after', mx, 's')
sys.exit(1)
