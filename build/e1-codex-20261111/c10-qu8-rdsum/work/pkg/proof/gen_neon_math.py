from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent
raw=(P/'lowered/neon/neon.normalized.c').read_text()
head='''typedef unsigned long long size_t;
/*@ Import Coq Require Import NeonMath.Model */
/*@ Extern Coq (n_min : Z -> Z -> Z) (n_doz : Z -> Z -> Z) */
'''
contracts={}
for name,model in [('min','n_min'),('doz','n_doz')]:
 m=re.search(r'static inline size_t '+name+r'\(size_t a, size_t b\) \{[^\n]+\}',raw);assert m
 c=m[0];i=c.index('{');contract=f'/*@ Require 0<=a && a<=18446744073709551615 && 0<=b && b<=18446744073709551615 && emp\n Ensure __return=={model}(a,b) && emp */\n'
 head+=c[:i]+contract+c[i:]+'\n';contracts[name]=dict(source=c,sha256=hashlib.sha256(c.encode()).hexdigest())
(P/'c/NeonMath/math.c').write_text(head)
(P/'c/NeonMath/origin.json').write_text(json.dumps(dict(source='proof/lowered/neon/neon.normalized.c',functions=contracts,scope='actual preprocessed XNNPACK min/doz helper bodies; no kernel rewriting'),indent=2)+'\n')
