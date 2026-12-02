import glob, subprocess, sys
run, tmo, par = sys.argv[1], sys.argv[2], sys.argv[3]
files = sorted(glob.glob(run + '/split/g_*.v'))
subprocess.run(['/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh', 'timeout', '1500', 'python3', 'pkgtools/run_files.py', run, tmo, par] + files)
