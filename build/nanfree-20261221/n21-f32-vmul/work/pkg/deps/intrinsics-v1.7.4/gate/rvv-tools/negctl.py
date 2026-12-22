"""negative control: flip one expected lane in a generated Dt file and require coqc to fail.  usage: negctl.py <coqdir> <file.v>
The flipped number is the last element of the first NON-EMPTY expected list (located by position, not by text), so the mutation always
lands in an expected value that the checker compares."""
import re, subprocess, sys, os
d, f = sys.argv[1], sys.argv[2]
t = open(os.path.join(d, f)).read()
m = re.search(r', \[(\d[^\]]*)\]\)\s*[;\]]', t)
a, b = m.start(1), m.end(1)
nums = t[a:b].split('; ')
nums[-1] = str(int(nums[-1]) ^ 1)
bad = t[:a] + '; '.join(nums) + t[b:]
out = os.path.join(d, 'NEG_' + f)
open(out, 'w').write(bad)
r = subprocess.run(['python3', '-I', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'coqc.py'), '-Q', d, 'VektoRvv', out],
                   capture_output=True, text=True, cwd=d)
print('negative control rc =', r.returncode, '(must be nonzero)')
sys.exit(0 if r.returncode != 0 else 1)
