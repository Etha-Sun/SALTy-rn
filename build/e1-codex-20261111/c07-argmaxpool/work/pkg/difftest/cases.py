"""Integer IEEE ordering oracle and deterministic whole-body test inputs.
No floating arithmetic or project intrinsic contracts are used by this oracle.
"""
import random

def nan(x):
    return x & 0x7fffffff > 0x7f800000

def gt(a,b):
    if nan(a) or nan(b) or a == b or (a & 0x7fffffff == 0 and b & 0x7fffffff == 0):
        return False
    ka = (~a & 0xffffffff) if a >> 31 else a ^ 0x80000000
    kb = (~b & 0xffffffff) if b >> 31 else b ^ 0x80000000
    return ka > kb

def fmax(a,b):
    if nan(a): return 0x7fc00000 if nan(b) else b
    if nan(b): return a
    if a & 0x7fffffff == 0 and b & 0x7fffffff == 0: return a & b
    return b if gt(b,a) else a

def case(name, xs, c=4):
    rows=[[x]*c+[0x42f60000]*4 for x in xs]
    return dict(id=name,p=1,k=len(xs),c=c,offset=0,step=0,ogap=0,igap=0,map=list(range(len(xs))),rows=rows)

def counterexamples():
    return [case('nan_first',[0x7fc12345,0x3f800000]),
            case('nan_changes_index',[0x7fc12345,0x3f800000,0x40000000]),
            case('nan_both_payload',[0x7fc12345,0xffc54321]),
            case('nan_multipass',[0x7fc12345]+[0x3f800000]*8+[0x40000000]),
            case('signed_zero', [0x80000000,0]),
            case('signed_zero_reverse',[0,0x80000000]),
            case('nan_late_control',[0x3f800000,0x7fc12345,0x40000000]),
            case('finite_tie_control',[0x3f800000,0x40000000,0x40000000,0xbf800000])]

def suite():
    rng=random.Random(707)
    ans=counterexamples()
    widths=[1,2,3,4,5,7,8,13,31,32,33,63,64,65,127,128,129,257]
    pools=[1,2,3,4,8,9,10,17,18,19,35]
    for k in pools:
        for c in widths:
            p=1+rng.randrange(3); off=rng.randrange(4); step=rng.randrange(3)
            rn=off+(p-1)*step+c+4
            rows=[]
            for _ in range(p*k):
                # Bit patterns of finite normal numbers; exact tie/ordering oracle.
                rows.append([rng.choice([0x3f800000,0xbf800000,0x40000000,0xc0000000,
                                        rng.randrange(0x00800000,0x7f800000)]) for _ in range(rn)])
            mapping=list(range(p*k))
            if k>2: mapping[1]=mapping[0]  # Legal repeated readonly row pointers.
            ans.append(dict(id=f'finite_k{k}_c{c}',p=p,k=k,c=c,offset=off,step=step,
                            ogap=rng.randrange(4),igap=rng.randrange(4),map=mapping,rows=rows))
    for c in (1,3,4,33,65,129):
        for k in (2,3,9,10,18,35):
            x=case(f'nan_k{k}_c{c}',[0x7fc12345]+[0x3f800000]*(k-1),c)
            ans.append(x)
            ans.append(case(f'zero_k{k}_c{c}',[0x80000000]+[0]*(k-1),c))
    # Finite edge values: subnormals, normal boundary, and largest magnitudes.
    for c in (1,4,33,65,129):
        ans.append(case(f'finite_edges_c{c}',
                        [0xff7fffff,0x80800000,0x807fffff,0x80000001,
                         0x00000001,0x007fffff,0x00800000,0x7f7fffff,0x7f7fffff],c))
        ans.append(case(f'zero_negative_finite_c{c}',[0xbf800000,0x80000000,0],c))
        ans.append(case(f'zero_positive_finite_c{c}',[0x80000000,0,0x3f800000],c))
    return ans

def encode(cases):
    lines=[str(len(cases))]
    for x in cases:
        lines.append(' '.join(str(x[k]) for k in ('p','k','c','offset','step','ogap','igap'))+' '+str(len(x['rows'])))
        lines.append(' '.join(map(str,x['map'])))
        lines.extend(' '.join(f'{v:08x}' for v in row) for row in x['rows'])
    return ('\n'.join(lines)+'\n').encode()

def oracle(case,side):
    out=[]
    for p in range(case['p']):
        for c in range(case['c']):
            xs=[case['rows'][case['map'][p*case['k']+k]][case['offset']+p*case['step']+c] for k in range(case['k'])]
            best,idx=xs[0],0
            for k,value in enumerate(xs[1:],1):
                update=gt(value,best)
                best=(value if update else best) if side=='A' else fmax(best,value)
                if update: idx=k & 0xffffffff
            out.append([f'{best:08x}',f'{idx:08x}'])
    return out

def stdout(cases,side):
    lines=[]
    for t,x in enumerate(cases):
        lines.append(f"CASE {t} {x['p']} {x['c']}")
        lines.extend(' '.join(pair) for pair in oracle(x,side))
        lines.append('FRAME 1')
    return ('\n'.join(lines)+'\n').encode()
