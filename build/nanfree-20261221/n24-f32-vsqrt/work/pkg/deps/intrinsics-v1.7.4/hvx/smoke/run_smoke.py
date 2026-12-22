import subprocess, sys
p = subprocess.run(['/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh', 'qcp', '--arch=64', '--endian=little', '--no-exec-info',
                    '--input-file=smoke.c', '--coq-output-dir=out', '--coq-logic-path=HvxLib'],
                   capture_output=True, text=True, cwd=sys.argv[1], timeout=300)
print(p.returncode)
print(p.stdout[-2500:])
print(p.stderr[-3000:])
