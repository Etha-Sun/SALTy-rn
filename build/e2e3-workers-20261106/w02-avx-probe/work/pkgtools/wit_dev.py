import importlib.util, sys
W = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work'
sys.argv = ['x']
spec = importlib.util.spec_from_file_location('chk', W + '/f32-vabs-avx-v2/proof/check.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
variables, var_types, pure, spatial = m.witness_statement(open(W + '/dev1/o/vabs_unit_exp_goal.v').read())
proof = open(W + '/f32-vabs-avx-v2/proof/witness/NonEmpty.v').read()
text, statement = m.witness_text(variables, var_types, pure, spatial, proof)
open(W + '/dev1/b/Probe/Witness.v', 'w').write(text)
