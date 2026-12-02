import importlib.util, sys, tempfile
P = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work/f32-vabs-avx-v2'
spec = importlib.util.spec_from_file_location('chk', P + '/proof/check.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
m.check_no_forbidden_text(P + '/proof/coq/Unit/vabs_manual.v')
print('positive ok')
t = tempfile.mktemp(suffix='.v')
open(t, 'w').write('Require Import A.B Axioms.\nAxiom foo : False.\n')
try:
    m.check_no_forbidden_text(t)
    print('MISSED')
except AssertionError:
    print('negative ok')
