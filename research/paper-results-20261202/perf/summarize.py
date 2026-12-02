#!/usr/bin/env python3
import csv
r=list(csv.DictReader(open('results-all.csv'))); d={(x['kernel'],x['shape'],x['variant'],x['vlen']):x for x in r}
print("| kernel | shape | total insns orig->fixed at VLEN 256 | delta total % (128/256/512) | delta vector % (128/256/512) | static bytes | outputs orig==fixed (all VLEN) |")
print("|---|---|---|---|---|---|---|")
seen=[]
for x in r:
    k=(x['kernel'],x['shape'])
    if k in seen: continue
    seen.append(k)
    dt=[];dv=[];m=True
    for l in ('128','256','512'):
        o=d[k+('orig',l)];f=d[k+('fixed',l)]
        dt.append(f"{100*(int(f['total_insns'])/int(o['total_insns'])-1):+.1f}"); dv.append(f"{100*(int(f['vector_insns'])/int(o['vector_insns'])-1):+.1f}")
        m&=o['checksum']==f['checksum']
    o=d[k+('orig','256')];f=d[k+('fixed','256')]
    print(f"| {k[0]} | {k[1]} | {o['total_insns']} -> {f['total_insns']} | {'/'.join(dt)} | {'/'.join(dv)} | {o['static_bytes']} -> {f['static_bytes']} | {'yes' if m else 'NO'} |")
