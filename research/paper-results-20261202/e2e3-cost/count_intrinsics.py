#!/usr/bin/env python3
"""Count contract declarations per ISA per library version (read-only).
Rule: top-level function declarations (identifier followed by '(' at line start after a type, ';' or spec comment)
in <ver>/<isa>/*.h (depth 2 only; baseline-*/strategies/... ignored); RVV: only *vlen256* headers
(the three VLEN headers are generated identically). 'distinct' strips qcpo_/qcp_p_/qcp_ prefixes."""
import re,os,sys,json,glob
ROOT='/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106'
def vkey(n):
    s=n.replace('intrinsics-v','');return [int(x) if x.isdigit() else 0 for x in s.split('.')]
vers=sorted([os.path.basename(d) for d in glob.glob(ROOT+'/intrinsics-v1*')],key=vkey)
decl=re.compile(r'^(?!typedef|#|//|\s)[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(',re.M)
def strip(t):
    t=re.sub(r'/\*@.*?\*/','',t,flags=re.S)   # spec comments
    t=re.sub(r'/\*.*?\*/','',t,flags=re.S)
    return t
def names(files):
    out=set()
    for f in files:
        t=strip(open(f,errors='replace').read())
        # join declaration lines to avoid multi-line signature issues
        for m in decl.finditer(t):
            n=m.group(1)
            if n in('if','while','for','return','sizeof'):continue
            out.add(n)
    return out
def norm(n):
    for p in('qcpo_','qcp_p_','qcp_'):
        if n.startswith(p):return n[len(p):]
    return n
res={}
for v in vers:
    d=f'{ROOT}/{v}'
    row={}
    for isa in('x86','neon','rvv','hvx','common'):
        fs=sorted(glob.glob(f'{d}/{isa}/*.h'))
        fs=[f for f in fs if not re.search(r'types|alias',f)]
        if isa=='rvv': fs=[f for f in fs if 'vlen256' in f]
        if isa=='common': fs=[f for f in fs if re.search(r'common_contracts(_v\d+)?\.h$',f)]
        n=names(fs)
        row[isa]={'declared':len(n),'distinct_norm':len({norm(x) for x in n}),'files':[os.path.basename(f) for f in fs]}
    res[v]=row
json.dump(res,open('intrinsics-counts.json','w'),indent=1)
print('version | x86 | neon | rvv(vlen256) | hvx | common  (declared / distinct-normalised)')
for v,r in res.items():
    print(v,' | '.join(f"{r[i]['declared']}/{r[i]['distinct_norm']}" for i in('x86','neon','rvv','hvx','common')))
