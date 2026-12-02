import os, sys, glob
d = sys.argv[1]
for f in sorted(glob.glob(os.path.join(d, 'Dt*.v'))):
    if not os.path.exists(f[:-2] + '.vo'):
        print('MISSING', os.path.basename(f), os.path.getsize(f))
