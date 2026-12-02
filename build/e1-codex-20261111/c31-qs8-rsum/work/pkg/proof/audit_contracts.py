#!/usr/bin/env python3
"""Compare shared-library signatures and entire contract text (whitespace only), including negative controls."""
import argparse,hashlib,json,re
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
a=argparse.ArgumentParser();a.add_argument('--isa',choices=['neon','rvv','common'],required=True);a.add_argument('--vlen',type=int);a.add_argument('--unit',required=True);a.add_argument('--out',required=True);args=a.parse_args()
lib=L/({'neon':'neon/neon_contracts.h','common':'common/common_contracts.h'}.get(args.isa,f'rvv/rvv_contracts_vlen{args.vlen}.h'));unit=Path(args.unit);text=unit.read_text();ref=lib.read_text();pat=r'floor|qcp_floor_i64|qcp_floor_u64' if args.isa=='common' else r'qcpo_\w+|qcp_p_\w+|qcp_copy_\w+|__riscv_vsetvl(?:max)?_\w+|qcp_assert';norm=lambda t:re.sub(r'\s+','',t)
def extract(s):
 out={}
 for m in re.finditer(r'(?m)^[ \t]*((?:unsigned long long|long long|void|int|int\d+_t|uint\d+_t|size_t|float|double)\s+('+pat+r')\s*\()',s):
  start=m.start(1);i=m.end()-1;depth=0
  while i<len(s):
   depth+=(s[i]=='(')-(s[i]==')');i+=1
   if not depth:break
  j=i
  while s[j].isspace():j+=1
  if not s.startswith('/*@',j):continue
  e=s.index('*/',j)+2;signature=s[start:i];contract=s[j:e];variant=contract[3:-2].strip().split()[0];variant=variant if variant in ('same','masked','aligned','partial')else'default';key=(m[2],variant)
  if key in out:
   assert key==('qcpo_vextq_s32','default'),'duplicate variant '+str(key)
   if tuple(map(norm,out[key]))!=tuple(map(norm,(signature,contract))):out[key]=('INVALID_DUPLICATE','INVALID_DUPLICATE')
   continue
  out[key]=(signature,contract)
 return out
def compare(candidate,provider):return set(candidate)==set(provider) and all(k in candidate and tuple(map(norm,candidate[k]))==tuple(map(norm,v))for k,v in provider.items())
provider=extract(ref);candidate=extract(text);assert provider
ok=compare(candidate,provider);mutations=[]
for i,(key,(sig,contract))in enumerate(provider.items()):
 if i>=3 and key[0] not in ('qcpo_vextq_s32','qcp_assert') and not key[0].startswith('__riscv_vsetvl') and not (key[0].startswith('qcp_copy_') and not any(x['symbol'].startswith('qcp_copy_') for x in mutations)):continue
 csig,ccontract=candidate[key];pattern=re.escape(csig)+r'\s*'+re.escape(ccontract)
 bad,n=re.subn(pattern,lambda m:csig+' '+ccontract.replace('Require','Require false &&',1),text,count=1);assert n==1
 mutations.append(dict(kind='Require-text',symbol=key[0],through_unit_contract_extractor=True,rejected=not compare(extract(bad),provider)))
 bad,n=re.subn(pattern,lambda m:csig.replace(key[0],key[0]+'_mutation',1)+' '+ccontract,text,count=1);assert n==1
 mutations.append(dict(kind='signature',symbol=key[0],through_unit_contract_extractor=True,rejected=not compare(extract(bad),provider)))
 if key[0]=='floor':
  bad,n=re.subn(pattern,lambda m:csig+' '+ccontract.replace('9007199254740991','9007199254740990'),text,count=1);assert n==1
  mutations.append(dict(kind='integer-bound',symbol=key[0],through_unit_contract_extractor=True,rejected=not compare(extract(bad),provider)))
st=dict(passed=ok and all(x['rejected']for x in mutations),whitespace_only=True,library=str(lib),library_sha256=hashlib.sha256(lib.read_bytes()).hexdigest(),unit=str(unit),unit_sha256=hashlib.sha256(unit.read_bytes()).hexdigest(),provider_count=len(provider),candidate_count=len(candidate),mutations=mutations,mismatch=[str(k)for k,v in provider.items()if k not in candidate or tuple(map(norm,candidate[k]))!=tuple(map(norm,v))]);Path(args.out).write_text(json.dumps(st,indent=2)+'\n');print('contracts',st['passed'],len(provider),len(st['mismatch']));raise SystemExit(0 if st['passed'] else 1)
