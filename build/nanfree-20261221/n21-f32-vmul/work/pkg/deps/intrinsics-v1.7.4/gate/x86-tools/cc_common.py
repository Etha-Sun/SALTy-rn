import subprocess, json, os, sys
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1])
rc = 0
for f in sys.argv[2:]:
    r = subprocess.run([ENV] + FL + ['-Q', d, 'CommonLib', os.path.join(d, f)], cwd=d, capture_output=True, text=True, timeout=1700)
    print(f, r.returncode, r.stdout[-300:], r.stderr[-300:])
    rc |= r.returncode
sys.exit(rc)
