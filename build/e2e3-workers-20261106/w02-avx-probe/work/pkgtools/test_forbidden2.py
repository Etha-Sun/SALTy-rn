import importlib.util
P = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work/f32-vabs-avx-v2'
spec = importlib.util.spec_from_file_location('chk', P + '/proof/check.py')
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
t = open('/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work/runs/r3/coq/Unit/vabs_unit_exp_proof_auto.v').read()
print('forbidden hit:', bool(m.FORBIDDEN.search(m.strip_coq_noise(t))))
