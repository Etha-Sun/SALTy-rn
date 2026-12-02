import importlib.util, sys
W = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work'
sys.argv = ['x']
spec = importlib.util.spec_from_file_location('chk', W + '/f32-vabs-avx-v2/proof/check.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
text = open(W + '/dev1/vabs_unit.c').read()
fns = m.parse_functions(text)
print(len(fns), 'functions')
for n, (b, c, calls) in fns.items():
    print(n, 'body' if b else 'decl', 'contract' if c else '-', sorted(calls) if b else '')
lib = {n for n, (b, c, calls) in fns.items() if not b and c}
print('LIB', sorted(lib))
print(m.check_closure(text, lib))
