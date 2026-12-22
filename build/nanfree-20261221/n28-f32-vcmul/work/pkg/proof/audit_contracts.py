#!/usr/bin/env python3
"""Check live providers, call closure, annotations-only body identity, and mutations."""
import argparse,json,re,subprocess,sys,time
from pathlib import Path
sys.dont_write_bytecode=True
from contract_gate import check_library,check_caller
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--spec-suffix',default='');a=p.parse_args()
rd=a.run_dir.resolve();lib=a.lib.resolve();PKG=Path(__file__).resolve().parents[1]
out=rd/'contract-audit';out.mkdir(exist_ok=False)
status=dict(commands=[],contracts={},caller_contracts={},closure={},partial=True,passed=False,rc=1)
def cpp(label,src):
 dst=out/(label+'.h');cmd=['timeout','300','prlimit','--as=34359738368','--','gcc','-E','-P','-CC','-nostdinc',str(src),'-o',str(dst)]
 t=time.monotonic();z=subprocess.run(cmd,capture_output=True,text=True)
 (out/(label+'.log')).write_text(z.stdout+z.stderr);status['commands'].append(dict(argv=cmd,rc=z.returncode,seconds=time.monotonic()-t))
 assert z.returncode==0,label
 return dst.read_text()
def code(s):return re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
def tokens(s):return re.findall(r'\w+|[^\s\w]',code(s))
def body(s,name):return s[s.index('void '+name+'('):]
try:
 for isa,v in [('neon',128),('rvv',128),('rvv',256),('rvv',512)]:
  tag=isa+str(v);unit=rd/tag
  raw=(rd/'lower-neon/unit.normalized.c' if isa=='neon' else rd/'lower-rvv/f32-vcmul.Bopt-rvv.lowered.c').read_text()
  b=body(raw,'test_'+isa);annotated=body((unit/'kernel.c').read_text(),'test_'+isa)
  assert tokens(b)==tokens(annotated),(tag,'C token mismatch')
  names=set(re.findall(r'\b((?:qcpo_|qcp_p_|qcp_copy_|__riscv_)\w+)\s*\(',code(b)))
  calls=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',code(b)))-{'if','for','while','sizeof','assert','test_'+isa}
  assert calls<=names|{'qcp_assert'},(tag,'unknown calls',calls-names-{'qcp_assert'})
  h=lib/('neon/neon_contracts.h' if isa=='neon'else f'rvv/rvv_contracts_vlen{v}.h')
  authority=cpp('authority-'+tag,h)
  status['contracts'][tag]=check_library(authority,(unit/'flat.c').read_text(),names)
  assert names and len(names)==(10 if isa=='neon'else 7),(tag,sorted(names))
  status['closure'][tag]=dict(body_functions=['test_'+isa],intrinsic_calls=sorted(names),builtin_assert=True,annotations_only=True)
  if isa=='rvv':
   caller=(rd/(f'spec{v}'+a.spec_suffix)/'flat.c').read_text()
   status['caller_contracts'][str(v)]=check_caller((rd/'neon128/flat.c').read_text(),(unit/'flat.c').read_text(),caller)
   assert (PKG/'spec/compare.c').read_text() in (rd/(f'spec{v}'+a.spec_suffix)/'kernel.c').read_text()
   assert (PKG/'spec.c').read_text().replace('E1_RVV_MAXVL',str(v//16)) in (rd/(f'spec{v}'+a.spec_suffix)/'kernel.c').read_text()
 status['passed']=True;status['rc']=0
except Exception as e:status['error']=repr(e)
finally:(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({k:status[k]for k in ['passed','rc']}))
raise SystemExit(status['rc'])
