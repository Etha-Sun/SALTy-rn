#!/usr/bin/env python3
"""Original, approved variant, and rule-generated-copy differential regression."""
import argparse, pathlib, os, json, hashlib, subprocess, resource, time, re
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--run-dir',type=pathlib.Path,required=True);p.add_argument('--neon-lowered',type=pathlib.Path,required=True);p.add_argument('--rvv-lowered',type=pathlib.Path,required=True)
a=p.parse_args();root=a.repo.resolve();pkg=pathlib.Path(__file__).resolve().parents[1];out=a.run_dir.resolve();out.mkdir(parents=True,exist_ok=False)
tools=root/'research/sol-pipeline-comparison-20261030/tools';nd=a.neon_lowered.resolve();rd=a.rvv_lowered.resolve()
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(out/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(out/'zig-local'))
status={'kind':'kernel_difftest','proof_complete':False,'passed':False,'commands':[]}
def run(name,cmd):
 cmd=['timeout','300','prlimit','--as=34359738368','--',*map(str,cmd)]; t=time.monotonic()
 r=subprocess.run(cmd,env=env,capture_output=True)
 (out/(name+'.stdout')).write_bytes(r.stdout);(out/(name+'.stderr')).write_bytes(r.stderr)
 status['commands'].append({'argv':cmd,'rc':r.returncode,'wall_seconds':time.monotonic()-t,'maxrss_children_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'log':name})
 assert r.returncode==0,(name,r.returncode)
 return r.stdout
try:
 ledger=json.loads((pkg/'ledger.json').read_text())
 for rel,h in {**ledger['frozen_sources_sha256'],**ledger['approved_variant']['sha256']}.items():assert hashlib.sha256((pkg/rel).read_bytes()).hexdigest()==h,rel
 common='#include <stdint.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <string.h>\n#include <assert.h>\n'
 neon=common+'''#include <arm_neon.h>
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define qcp_assert(x) assert(x)
struct xnn_u8_minmax_params { struct { uint32_t min; uint32_t max; } scalar; };
'''
 body=(nd/'unit.normalized.c').read_text();body=body[body.index('void test_neon('):];(out/'neon-body.c').write_text(body)
 cases='\n#define KERNEL test_neon\n#include "'+str(pkg/'difftest/cases.h')+'"\n'
 sources={'A':neon+'#include "'+str(pkg/'impl/u8-vclamp.A-neon.c')+'"'+cases,
 'A-lowered':neon+'#include "'+str(nd/'qcp_neon_ptr_ops.h')+'"\n#include "'+str(out/'neon-body.c')+'"'+cases}
 for name,source in [('Bopt',pkg/'impl/u8-vclamp.Bopt-rvv.c'),('Bfixed',pkg/'variants/u8-vclamp.Bopt_fixed-rvv.c'),('Bfixed-lowered',rd/'u8-vclamp.Bopt_fixed-rvv.lowered.c')]:
  sources[name]=common+'#include "'+str(source)+'"\n#define KERNEL test_rvv\n#include "'+str(pkg/'difftest/cases.h')+'"\n'
 # Inspect the exact translation units and the fresh generated provider bodies.
 copy_groups=[('neon',body,nd/'qcp_neon_ptr_ops.h',['qcp_copy_uint8x16_t','qcp_copy_uint8x8_t']),
              ('rvv',(rd/'u8-vclamp.Bopt_fixed-rvv.lowered.c').read_text(),rd/'qcp_rvv_ptr_ops.h',['qcp_p_copy_vuint8m8_t'])]
 assert str(nd/'qcp_neon_ptr_ops.h') in sources['A-lowered']
 assert str(rd/'u8-vclamp.Bopt_fixed-rvv.lowered.c') in sources['Bfixed-lowered']
 assert '#include "qcp_rvv_ptr_ops.h"' in copy_groups[1][1]
 helper_evidence={}
 for side,caller,header,names in copy_groups:
  text=header.read_text()
  for name in names:
   assert re.search(r'\b'+name+r'\s*\(',caller),name
   assert re.search(r'(?:#define\s+'+name+r'\s*\(|static\s+inline\s+void\s+'+name+r'\s*\([^;]*\)\s*\{)',text),name
  helper_evidence[side]={'header_sha256':hashlib.sha256(header.read_bytes()).hexdigest(),'called_helpers':names}
 for f in [pkg/'difftest/cases.h',pkg/'difftest/tuple_helpers.h',pkg/'difftest/rvv_intrinsics.c',pkg/'spec/compare.c']:
  assert not re.search(r'#\s*define\s+qcp_(?:p_)?copy_|\bvoid\s+qcp_(?:p_)?copy_',f.read_text()),str(f)
 status['generated_copy_provider_checks']=helper_evidence
 for name,s in sources.items():
  assert '#define qcp_copy_' not in s and '#define qcp_p_copy_' not in s
  (out/(name+'.c')).write_text(s)
  neon_side=name.startswith('A')
  flags=['-target','aarch64-linux-musl','-DQCP_XC_ALIASCHECK'] if neon_side else ['-target','riscv64-linux-musl','-mcpu=baseline_rv64+v']
  run('compile-'+name,[tools/'ziglang/zig','cc',*flags,'-O2','-static','-ffp-contract=off',out/(name+'.c'),'-o',out/name])
 lengths=[*range(1,18),31,32,33,63,64,65,127,128,129,255,256,257,511,512,513,1023,1024,1025,1537]
 bounds=[(0,255),(20,200),(0,0),(128,128),(1,254),(254,255),(0,1),(1,0),(255,0),(200,20),(10,9),(0,200),(20,255)]
 cases=[(n,lo,hi,pt) for n in lengths for lo,hi in bounds for pt in range(4)]
 def split(data):
  offset=0;result=[]
  for n,*_ in cases:result.append(data[offset:offset+n]);offset+=n
  assert len(data)==offset;return result
 results={};stats={}
 for version,qa,qr in [('7.2',tools/'qemu-aarch64-static',tools/'qemu-riscv64-static'),('11.1.3',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')]:
  for name in sources:
   if name.startswith('A'):
    key=name+'-'+version;results[key]=split(run(key,[qa,out/name]))
   else:
    for vl in [128,256,512]:
     key=f'{name}-{version}-{vl}';results[key]=split(run(key,[qr,'-cpu',f'rv64,v=true,vlen={vl},elen=64',out/name]))
 reference=results['A-7.2']
 for key,rows in results.items():
  mismatch=ordered=unordered=0
  for (n,lo,hi,pt),expected,actual in zip(cases,reference,rows):
   different=actual!=expected;mismatch+=different
   if lo<=hi:ordered+=different
   else:unordered+=different
  stats[key]={'cases':len(cases),'mismatch_calls':mismatch,'ordered_mismatch_calls':ordered,'unordered_mismatch_calls':unordered}
  if key.startswith('A'):assert rows==reference
  elif key.startswith('Bfixed'):assert ordered==0 and unordered>0
  else:assert ordered>0
 for version in ['7.2','11.1.3']:
  for vl in [128,256,512]:assert results[f'Bfixed-{version}-{vl}']==results[f'Bfixed-lowered-{version}-{vl}']
 idx=cases.index((64,20,200,0));assert reference[idx]==bytes([100])*64
 xidx=cases.index((1,1,0,0));assert reference[xidx]==bytes([1])
 for key,rows in results.items():
  if key.startswith('Bopt'):assert rows[idx]==bytes(64)
  if key.startswith('Bfixed'):assert rows[xidx]==bytes([0])
 widx=cases.index((1,0,1,1))
 for key,rows in results.items():
  if key.startswith(('A','Bfixed')):assert rows[widx]==bytes([0])
 status.update(comparator_original_body_executed=True,concrete_witness_reproduced=True,passed=True,cases_per_scenario=len(cases),scenarios=len(results),statistics=stats,copy_helpers_original_body_executed=True,original_layout_counterexample=True,original_order_counterexample=True)
finally:(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({k:status.get(k) for k in ['passed','cases_per_scenario','scenarios','original_layout_counterexample','original_order_counterexample']}))
