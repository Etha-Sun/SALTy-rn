"""Source/contract boundaries, call closure, and mutation checks for the generated C units."""
import argparse,hashlib,json,re,subprocess,sys,time
from pathlib import Path
sys.dont_write_bytecode=True
from paths import PKG,LIB
p=argparse.ArgumentParser();p.add_argument('--run-root',required=True);a=p.parse_args();root=Path(a.run_root).resolve();r=root/'audit';r.mkdir(exist_ok=False)
s=dict(rc=3,partial=True,scope='source and contract boundary checks',whole_kernel_verified=False,commands=[],units=[])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def cpp(label,path):
 cmd=['timeout','120','prlimit','--as=34359738368','--','gcc','-x','c','-E','-P','-CC',str(path),'-o',str(r/(label+'.c'))];t=time.monotonic();q=subprocess.run(cmd,capture_output=True,text=True)
 s['commands'].append(dict(argv=cmd,rc=q.returncode,seconds=time.monotonic()-t));(r/(label+'.log')).write_text(q.stdout+q.stderr)
 assert q.returncode==0,label
 return (r/(label+'.c')).read_text()
def declaration(text,name):
 m=re.search(r'(?m)^[^\n;{}]*\b'+re.escape(name)+r'\s*\(',text);assert m,name
 i=text.index('(',m.start());depth=1;j=i+1
 while depth:
  depth+=(text[j]=='(')-(text[j]==')');j+=1
 sig=text[m.start():j];k=j
 while text[k].isspace():k+=1
 assert text.startswith('/*@',k),(name,text[k:k+80]);e=text.index('*/',k)+2
 return sig,text[k:e],e
def cbody(text,name):
 sig,ann,e=declaration(text,name);j=e
 while text[j].isspace():j+=1
 assert text[j]=='{',name
 depth=1;k=j+1
 # Generated C bodies contain no brace-bearing string literals.
 clean=re.sub(r'/\*.*?\*/|//[^\n]*','',text[j:],flags=re.S);k=1
 while depth:
  depth+=(clean[k]=='{')-(clean[k]=='}');k+=1
 return clean[:k]
def normalized(text):return re.findall(r'\w+|[^\s\w]',text)
try:
 baseline={'neon':cpp('library-neon',LIB/'neon/neon_contracts.h')}
 for v in [128,256,512]:baseline['rvv'+str(v)]=cpp('library-rvv'+str(v),LIB/f'rvv/rvv_contracts_vlen{v}.h')
 primitive=normalized('/*@ Require c != 0 && emp Ensure emp */')
 for label in ['neon','rvv128','rvv256','rvv512']:
  text=(root/label/'unit.c').read_text();entry='test_neon' if label=='neon' else 'test_rvv';body=cbody(text,entry)
  calls=sorted(set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',body))-{'if','for','while','sizeof','return','_Alignof'})
  assert calls and 'qcp_assert' in calls
  providers=[]
  for name in calls:
   actual=declaration(text,name)
   if name=='qcp_assert':assert normalized(actual[1])==primitive;continue
   assert name.startswith(('qcpo_','qcp_copy_','qcp_p_','__riscv_vsetvl')),name
   expected=declaration(baseline[label],name)
   assert actual[:2]==expected[:2],(label,name,'intrinsic contract changed')
   changed=actual[1].replace('Require','Require 0 == 1 && ',1)
   assert changed!=actual[1] and (actual[0],changed)!=expected[:2],(label,name,'mutation missed')
   providers.append(dict(name=name,signature_sha256=hashlib.sha256(actual[0].encode()).hexdigest(),contract_sha256=hashlib.sha256(actual[1].encode()).hexdigest(),mutation_rejected=True))
  assert providers
  assert not re.search(r'\b(?:memcpy|memmove|malloc|free|floor)\s*\(',body)
  s['units'].append(dict(label=label,entry=entry,callees=calls,providers=providers,closed_at='unified bodyless intrinsic contracts plus the checked assert primitive'))
 # Public declarations must be the same contracts as the actual bodies.
 for v in [128,256,512]:
  spec=(root/f'spec{v}/unit.c').read_text();assert re.search(r'enum\s+c32_profile\s*\{\s*C32_LANES\s*=\s*'+str(v//4)+r'\s*\}',spec)
  for side,entry in [('neon','test_neon'),('rvv'+str(v),'test_rvv')]:
   actual=declaration((root/side/'unit.c').read_text(),entry)
   expected=declaration(spec,entry)
   assert normalized(actual[0])==normalized(expected[0]),(v,entry,'signature')
   assert normalized(actual[1])==normalized(expected[1].replace('C32_LANES',str(v//4))),(v,entry,'public contract drift')
  wrapper=cbody(spec,'equivalent');assert set(re.findall(r'\b(test_\w+)\s*\(',wrapper))=={'test_neon','test_rvv'}
  assert re.search(r'return\s*\*neon_output\s*==\s*\*rvv_output\s*;',wrapper)
 dt=json.loads((root/'difftest/status.json').read_text());assert dt['rc']==0 and dt['finite_regression_passed'] and dt['generated_copy_bodies_executed'] and dt['scenarios']==14
 for row in dt['commands']:
  if row['name'].startswith('build-'):
   assert all(x in row['argv'] for x in ['-O2','-static','-ffp-contract=off']);assert '-DNDEBUG' not in row['argv']
 harness=(PKG/'difftest/originals.c').read_text();assert '#include LOWERED_NEON_OPS' in harness and '#include LOWERED_NEON_BODY' in harness and '#include LOWERED_RVV_BODY' in harness
 assert not re.search(r'#\s*define\s+qcp_(?:p_)?copy_',harness)
 for label in ['neon','rvv']:
  header=root/'lower'/label/('qcp_neon_ptr_ops.h' if label=='neon' else 'qcp_rvv_ptr_ops.h');assert header.exists()
  assert re.search(r'(?:#define\s+qcp_copy_|static\s+inline\s+void\s+qcp_p_copy_)',header.read_text()),label
  s[label+'_generated_copy_header_sha256']=sha(header)
 s.update(rc=0,partial=False,contracts_byte_identical=True,public_contracts_match=True,all_contract_mutations_rejected=True,copy_bodies_executed=True)
except Exception as e:s.update(rc=1,error=str(e))
finally:(r/'status.json').write_text(json.dumps(s,indent=2)+'\n')
print(json.dumps({k:v for k,v in s.items() if k in ['rc','partial','error','contracts_byte_identical','public_contracts_match']}));sys.exit(s['rc'])
