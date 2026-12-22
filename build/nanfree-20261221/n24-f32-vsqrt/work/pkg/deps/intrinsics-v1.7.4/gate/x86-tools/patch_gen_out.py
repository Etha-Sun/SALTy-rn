p = 'tools/gen_lib.py'
t = open(p).read()
t = t.replace("os.path.join(HERE, 'lib/x86/X86Lib.v')", "os.path.join(OUT, 'X86Lib.v')")
t = t.replace("os.path.join(HERE, 'lib/x86/x86_contracts.h')", "os.path.join(OUT, 'x86_contracts.h')")
t = t.replace("os.path.join(HERE, 'lib/x86/ops.json')", "os.path.join(OUT, 'ops.json')")
t = t.replace("    os.makedirs(os.path.join(HERE, 'lib/x86'), exist_ok=True)\n", "    os.makedirs(OUT, exist_ok=True)\n")
t = t.replace("CT = {'m256'", "OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'lib/x86')\nCT = {'m256'", 1)
open(p, 'w').write(t)
print(t.count('OUT'))
