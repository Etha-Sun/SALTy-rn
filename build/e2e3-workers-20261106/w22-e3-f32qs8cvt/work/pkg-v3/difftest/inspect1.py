import json,sys
d=json.load(open(sys.argv[1]))
cfg=sys.argv[2]; key=sys.argv[3]
recs=d[cfg][key]
nz=[r for r in recs if int(r[3])!=0 or int(r[2])!=0]
print(len(nz),'blocks with nonzero')
from collections import Counter
print(Counter((int(r[2]),int(r[3])) for r in nz).most_common(12))
print(nz[:5], nz[-3:])
