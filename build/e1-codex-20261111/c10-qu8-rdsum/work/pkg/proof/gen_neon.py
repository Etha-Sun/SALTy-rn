from pathlib import Path
import argparse,json,re,hashlib
p=argparse.ArgumentParser();p.add_argument('--vlen',type=int,default=128,choices=[128,256,512]);p.add_argument('--out',required=True);p.add_argument('--signed-input',required=True);a=p.parse_args()
from paths import PKG, REPO, LIB
P=PKG/'proof'
D=Path(a.out);D.mkdir(parents=True,exist_ok=False)
ann=json.loads((P/'reuse/neon.annotations.old.json').read_text())
signed=Path(a.signed_input)
approval=json.loads((PKG/'ledger.json').read_text())['compatibility_rewrites'][0]
assert hashlib.sha256(signed.read_bytes()).hexdigest()==approval['signed_lowered_sha256']
raw=signed.read_text();raw=raw[raw.index('void test_neon('):];s=raw
# A conversion of old mathematical lane assertions into array assertions; no intrinsic contracts reused.
def args(text):
 parts=[];depth=0;start=0
 for i,c in enumerate(text):
  if c=='(':depth+=1
  elif c==')':depth-=1
  elif c==',' and not depth:parts.append(text[start:i].strip());start=i+1
 parts.append(text[start:].strip());return parts
def stores(text):
 found=[]
 for m in re.finditer(r'store\(',text):
  depth=1;i=m.end()
  while depth:
   if text[i]=='(':depth+=1
   elif text[i]==')':depth-=1
   i+=1
  aa=args(text[m.end():i-1]);assert len(aa)==3
  mm=re.fullmatch(r'&\((\w+)\.s(\d+)\)',aa[0])
  if mm:found.append((m.start(),i,mm[1],int(mm[2]),aa[1],aa[2]))
 groups=[];i=0
 while i<len(found):
  first=found[i];tag=first[4];n={'unsigned int':4,'unsigned short':8}[tag];g=found[i:i+n];assert len(g)==n
  assert [q[3] for q in g]==list(range(n)) and all(q[2]==first[2] and q[4]==tag for q in g),(first,g)
  assert all(re.fullmatch(r'\s*\*\s*',text[g[j][1]:g[j+1][0]]) for j in range(n-1))
  arr={'unsigned int':'UIntArray','unsigned short':'UShortArray'}[tag]
  groups.append((first[0],g[-1][1],f'{arr}::full({first[2]}.s,{n},n_list{n}('+','.join(q[5] for q in g)+'))'));i+=n
 for lo,hi,r in reversed(groups):text=text[:lo]+r+text[hi:]
 return text
N=a.vlen//4
def transform(t):
 t=t.replace('rows@pre<=18446744073709551615','rows@pre<=16777216')
 text=stores(t).replace('(Zlength(Init)==channels@pre)','(Zlength(Init)<=channels@pre) && (channels@pre<=Zlength(Init))')
 text=text.replace('(rd_bit4(channels)+rd_bit2(channels)+(channels&1)==channels)','(rd_bit4(channels)+rd_bit2(channels)+(channels&1)<=channels) && (channels<=rd_bit4(channels)+rd_bit2(channels)+(channels&1))')
 facts=f'vsl_ok({N},vf)'
 if '(channels<32)' in text:
  facts+=' && rd_bit2(channels)==(channels&2) && rd_bit4(channels)==(channels&4)'
  facts+=' && rd_bit2(channels)==2*((channels/2)%2) && 0<=((channels/2)%2) && ((channels/2)%2)<=1'
  facts+=' && rd_bit4(channels)==4*((channels/4)%2) && 0<=((channels/4)%2) && ((channels/4)%2)<=1'
  facts+=' && 0<=rd_bit2(channels) && rd_bit2(channels)<=channels && 0<=rd_bit4(channels) && rd_bit4(channels)<=channels'
  facts+=' && 0<=(channels&1) && (channels&1)<=1 && channels%8==rd_bit4(channels)+rd_bit2(channels)+(channels&1)'
 return text.replace('rd_mem(M)',facts+' && rd_mem(M)',1)
pre=(PKG/'spec/public-contract.template').read_text().rstrip('\n').replace('@N@',str(N));s=s.replace('\n{\n','\n'+pre+'\n{\n',1)
for row in ann['invariants']:
 t=transform(row['text']);anchor=row['anchor'].replace('rdsum_min252(r)','min(r, 252)')
 if anchor=='    while (channels != 0) {':
  anchor='    } while (channels != 0);';assert s.count(anchor)==1
  s=s.replace(anchor,'    }\n'+t+'\n    while (channels != 0);')
 else:
  matches=list(re.finditer(r'(?m)^'+re.escape(anchor)+r'$',s));assert len(matches)==1,(anchor,len(matches));m=matches[0];s=s[:m.start()]+t+'\n'+s[m.start():]
for row in ann['assertions']:
 anchor=row['after'];t=transform(row['text'])
 if 'current_batch <= 6' in anchor:
  offsets=[0,8,16,24] if anchor.startswith('        if ') else [0]
  width=16 if offsets==[0,8,16,24] else 8
  windows=' && '.join(f'rd_window(M,(i{k}+{o}),{width})' for k in range(7) for o in offsets)
  t=t.replace('rd_mem(M)',windows+' && rd_mem(M)',1)
 anchor=re.sub(r'if XNN_UNPREDICTABLE\(([^\n]+)\)',r'if (!!(\1))',anchor)
 anchor=re.sub(r'vst1q_u32\(output, (\w+)\)',r'qcpo_vst1q_u32(output, &\1)',anchor)
 anchor=anchor.replace('vacc0 = vacc1;','qcp_copy_uint32x4_t(&vacc0, &vacc1);')
 if 'vacc0 = vextq_u32' in anchor:continue # the following unconditional assertion is the common join cut
 matches=list(re.finditer(r'(?m)^'+re.escape(anchor),s));assert len(matches)==1,(anchor,len(matches));m=matches[0];s=s[:m.end()]+'\n'+t+s[m.end():]
# Bind each readonly byte load to its exact RDMap window. The checked window strategies restore loans.
def load(m):
 call,name,pointer=m[0],m[1],m[2];pointer=re.sub(r'&(\w+)\[(\d+)\]',r'(\1+\2)',pointer);n=16 if 'vld1q' in name else 8
 return call+f' /*@ where base={pointer}, idx=0, n={n}, L=rd_read(M,{pointer},{n}) */'
s=re.sub(r'(qcpo_vld1q?_u8)\(&\w+, ([^;]+?)\)',load,s)
# Output reads retain the full output array view (the store/split frontiers are checked by QCP).
out_count=0
def outload(m):
 global out_count
 out_count+=1;ptr=m[2]
 # The wide block and the two-vector tail read all outputs before storing.
 # Keep that array view separate from the advancing read cursor. Bind the
 # mathematical index directly rather than a nested C pointer subtraction.
 offset=str((out_count-1)*4) if out_count<=8 else ('4' if out_count==10 else ('rd_bit4(channels)' if out_count==12 else '0'))
 idx=f'(channels@pre-channels)+{offset}'
 done='(channels@pre-channels)' if out_count<12 else '(channels@pre-channels)+rd_bit4(channels)'
 value=f'rd_partial(M,input@pre,rows@pre,channels@pre,input_stride@pre,{done},Init)'
 binding=f'S=n_some({value})' if 'vld1q' in m[1] else f'L={value}'
 return m[0]+f' /*@ where base=output@pre, n=channels@pre, idx={idx}, {binding} */'
s=re.sub(r'(qcpo_vld1q?_u32)\(&\w+, ([^;]+?)\)',outload,s)
s=re.sub(r'(qcpo_vst1(q?)_u32\(output, &\w+\))',lambda m:m[1]+f' /*@ where m={4 if m[2] else 2} */',s)
assert out_count==12,out_count
# R53 provider has a shared integer contract and needs no floating ghost binding.
tokens=lambda x:re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',x,flags=re.S));assert tokens(s)==tokens(raw)
published=(LIB/'neon/neon_contracts.h').read_text()
# QCP selects the last declared specification when no name is supplied.
# R31 has already made the two vext inputs distinct with an actual copy.
# Select the published ordinary contract by declaration order only: retain
# every published declaration byte-for-byte, including the named same case.
decls=published.splitlines(keepends=True)
ext=[i for i,line in enumerate(decls) if line.startswith('void qcpo_vextq_u32(')]
assert len(ext)==2 and '/*@ With ' in decls[ext[0]] and '/*@ same With ' in decls[ext[1]]
decls[ext[0]],decls[ext[1]]=decls[ext[1]],decls[ext[0]]
selected=''.join(decls)
assert sorted(selected.splitlines(keepends=True))==sorted(published.splitlines(keepends=True))
head=selected+'\n'+(P/'c/Neon/model.h').read_text()+'\n'+(P/'c/MemoryWindow/window_def.h').read_text()+f'\n/*@ include strategies "{P}/c/MemoryWindow/window.strategies" */\n'
head+=(P/'c/Neon/neon_array_def.h').read_text()+f'\n/*@ include strategies "{P}/c/Neon/kernel_neon_array.strategies" */\n'
head+=f'\n/*@ include strategies "{LIB}/neon/strategies/neon_array.strategies" */\n'
head+=(LIB/'common/common_contracts.h').read_text()+'\n'
head+='typedef unsigned long long uintptr_t;\nstruct xnn_qs8_rsum_params { char _; };\n'
head+='extern const char __func__[1];\n'
head+='void __assert_fail(const char *a, const char *f, unsigned int l, const char *fn) /*@ Require 0==1 && emp Ensure emp */;\n'
head+=(P/'c/NeonMath/math.c').read_text().replace('typedef unsigned long long size_t;\n','',1)
(D/'neon.c').write_text(head+s)
(D/'generation-input.json').write_text(json.dumps(dict(vlen=a.vlen,raw_body_sha256=hashlib.sha256(raw.encode()).hexdigest(),same_c_tokens=True,reused='mathematical loop/assertion annotations only; old intrinsic contracts excluded'),indent=2)+'\n')
print(D/'neon.c')
