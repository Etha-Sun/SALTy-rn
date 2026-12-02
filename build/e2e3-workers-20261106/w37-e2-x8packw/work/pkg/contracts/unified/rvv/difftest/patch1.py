import os
HERE = os.path.dirname(os.path.abspath(__file__))
p = os.path.join(HERE, 'gen_difftest.py')
s = open(p).read()
a = s.index("def gen_op_c(n):")
b = s.index("def gen_mem_c(")
new = open(os.path.join(HERE, 'new_gen_op_c.txt')).read()
s = s[:a] + new + s[b:]
a = s.index("def c_load_reg")
b = s.index("def lm_of(ctype)")
s = s[:a] + s[b:]
open(p, 'w').write(s)
