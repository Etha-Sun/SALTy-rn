p = 'tools/gen_lib.py'
t = open(p).read()
t = t.replace("qcpo%s", "qcpo_%s").replace("qcpo_mm", "qcpo__mm")
open(p, 'w').write(t)
print(t.count('qcpo_%s'), t.count('qcpo__mm'))
