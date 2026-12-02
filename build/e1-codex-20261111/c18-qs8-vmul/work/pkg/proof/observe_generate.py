from environment import repo_root
"""Generate the functional wrapper with unchanged observer C tokens."""
import pathlib,re,json,argparse,subprocess,time,hashlib
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);a.add_argument('--tolerance',action='store_true');a.add_argument('--vlen',type=int,choices=[128,256,512],default=128);x=a.parse_args();D=pathlib.Path(x.run_dir).resolve();assert not D.exists() or not any(D.iterdir());D.mkdir(parents=True);(D/'qcp').mkdir()
bridge=(P/'proof/bridge/bridge.h').read_text();bridge=re.sub(r'^#include.*\n','',bridge,flags=re.M)
source=(P/('spec-tolerance.c' if x.tolerance else 'spec-observe.c')).read_text();source=re.sub(r'^#include.*\n','',source,flags=re.M)
head='''typedef signed char int8_t;typedef unsigned char uint8_t;typedef short int16_t;typedef unsigned short uint16_t;typedef int int32_t;typedef unsigned int uint32_t;typedef unsigned long long size_t;
'''+(P/'proof/frontend/params.h').read_text()+'\n#define C18_VLMAX '+str(x.vlen//4)+'\n'+(P/'proof/strategies/cmp_public/cmp_public_def.h').read_text()+'\n'
S=P/'proof/strategies/cmp_public';head+=f'/*@ include strategies "{S}/cmp_public.strategies" */\n'
text=head+bridge+'\n'+(P/'proof/comparator/compare.h').read_text()+'\n'+source
text=re.sub(r'/\*@.*?\*/',lambda m:m[0].replace('C18_VLMAX',str(x.vlen//4)),text,flags=re.S)
(D/'unit.c').write_text(text);subprocess.run(['gcc','-E','-P','-CC','-nostdinc',str(D/'unit.c'),'-o',str(D/'flat.c')],check=True)
cmd=['prlimit','--as=17179869184:17179869184','--','timeout','600',str(R/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(D/'flat.c'),'--coq-output-dir='+str(D/'qcp'),'--coq-logic-path=Qs8Observe','-slp',str(S),'cmp_public'];t=time.time();p=subprocess.run(cmd,capture_output=True,timeout=630);(D/'generate.log').write_bytes(p.stdout+p.stderr);st={'tolerance':x.tolerance,'vlen':x.vlen,'command':cmd,'qcp_rc':p.returncode,'seconds':time.time()-t,'partial':True,'rc':3 if p.returncode==0 else p.returncode,'flat_sha256':hashlib.sha256((D/'flat.c').read_bytes()).hexdigest()};(D/'status.json').write_text(json.dumps(st,indent=2));print(json.dumps(st,indent=2));raise SystemExit(st['rc'])
