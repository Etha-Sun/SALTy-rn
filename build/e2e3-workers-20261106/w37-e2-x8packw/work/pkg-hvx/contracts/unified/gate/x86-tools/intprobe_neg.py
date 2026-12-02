"""Negative control for intprobe.py cmp: flip one output word of three different ops in a copy of the hardware output;
cmp must then report mismatches for every package that models those ops."""
import os
D = 'scratch/intprobe'
out = []
cnt = {}
for l in open(os.path.join(D, 'hw_int.out')):
    p = l.split()
    if p[0] in ('packs_epi16', 'shuffle_epi8_128', 'srli_epi64_128') and cnt.get(p[0], 0) < 1 and p[1] in ('0', '1') and int(p[2]) == 3:
        p[3] = str((int(p[3]) ^ 1) & 0xFFFFFFFF)
        cnt[p[0]] = cnt.get(p[0], 0) + 1
        l = ' '.join(p) + '\n'
    out.append(l)
open(os.path.join(D, 'hw_int_mut.out'), 'w').writelines(out)
print('mutated', cnt)
