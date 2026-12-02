#!/usr/bin/env python3
"""Execute every generated copy helper through its unchanged native header."""
import argparse, concurrent.futures as cf, importlib.util, json, os, pathlib, re, subprocess, time
P=pathlib.Path(__file__).resolve().parents[1]
sp=importlib.util.spec_from_file_location('original_tests',P/'difftest/original_data.py')
K=importlib.util.module_from_spec(sp);sp.loader.exec_module(K)
PRELUDE='''#include <stdint.h>
#include <stdio.h>
#include <string.h>
static uint32_t values[]={0,0x80000000,1,0x80000001,0x7f800000,0xff800000,
  0x7f812345,0xff812345,0x7fc12345,0x3f800000,0xbf800000,0x7f7fffff};
'''
def source(header,side,names):
    s=PRELUDE+'#include "'+str(header)+'"\nint main(void) { unsigned long checks=0;\n'
    for name in names:
        if side=='neon':
            ty=name.removeprefix('qcp_copy_');width=4 if ty=='float32x4_t' else 2
            assert ty in ('float32x4_t','float32x2_t')
            load='vld1q_f32' if width==4 else 'vld1_f32';save='vst1q_f32' if width==4 else 'vst1_f32'
            s+=f'''for(unsigned t=0;t<64;t++) {{
 uint32_t bits[{width}],actual[{width}]; float input[{width}],output[{width}];
 for(unsigned j=0;j<{width};j++) bits[j]=values[(t+j)%12] ^ ((t/12)*0x12345u);
 memcpy(input,bits,sizeof(bits)); {ty} a={load}(input), b;
 {name}(&b,&a); {save}(output,b); memcpy(actual,output,sizeof(actual));
 if(memcmp(bits,actual,sizeof(bits))) return 1; checks+={width}; }}\n'''
        else:
            ty=name.removeprefix('qcp_p_copy_');m=int(re.search(r'm([24])_t$',ty)[1])
            s+=f'''for(unsigned t=0;t<12;t++) for(unsigned avl=1;avl<=65;avl++) {{
 uint32_t bits[128],actual[128]; float input[128],output[128];
 for(unsigned j=0;j<128;j++) bits[j]=values[(t+j)%12] ^ ((j/12)*0x12345u);
 memcpy(input,bits,sizeof(bits)); size_t vl=__riscv_vsetvl_e32m{m}(avl);
 {ty} a=__riscv_vle32_v_f32m{m}(input,vl), b;
 {name}(&b,&a); __riscv_vse32_v_f32m{m}(output,b,vl);
 memcpy(actual,output,4*vl); if(memcmp(bits,actual,4*vl)) return 1; checks+=vl; }}\n'''
    return s+'printf("%lu\\n",checks); return checks==0; }\n'
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--a-lowering',type=pathlib.Path,required=True);ap.add_argument('--b-lowering',type=pathlib.Path,required=True)
    ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args()
    if a.jobs!=32:ap.error('jobs must be 32')
    out=a.run_dir.resolve()
    if out.exists() and any(out.iterdir()):ap.error('run-dir must be empty')
    out.mkdir(parents=True,exist_ok=True);st={'jobs':32,'formal_complete':False,'scope':'native generated-copy bodies only; not a Cbody proof','commands':[],'headers':{},'rc':1}
    start=time.time()
    def run(cmd,label,env=None):
        limit=300;t=time.time()
        try:p=subprocess.run(cmd,capture_output=True,text=True,timeout=limit,env=env)
        except subprocess.TimeoutExpired as e:
            st['commands'].append({'argv':cmd,'rc':124,'seconds':time.time()-t,'timeout':limit})
            for suffix,data in [('stdout',e.stdout),('stderr',e.stderr)]:
                (out/(label+'.'+suffix)).write_bytes(data.encode() if isinstance(data,str) else data or b'')
            raise
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        st['commands'].append({'argv':cmd,'rc':p.returncode,'seconds':time.time()-t,'timeout':limit})
        if p.returncode:raise RuntimeError(label+' failed')
        return p.stdout
    try:
        pins={n:K.sha(pathlib.Path(f)) for n,f in K.ENVIRONMENT['native_tools'].items()}
        pins.update({n:K.sha(P/n) for n in ['difftest/original_kernel.c','difftest/original_replay.py']})
        assert pins==json.loads((P/'difftest/tool-pins.json').read_text()),'tool identity changed'
        st['tools']=pins
        tasks=[]
        for kernel in ['f32-gemm-minmax','f32-igemm-minmax']:
            for side,root,header in [('neon',a.a_lowering.resolve()/(kernel+'.A-neon')/'lowered','qcp_neon_ptr_ops.h'),
                                      ('rvv',a.b_lowering.resolve()/(kernel+'.Bopt-rvv')/'lowered','qcp_rvv_ptr_ops.h')]:
                h=root/header;code=h.read_text();names=sorted(set(re.findall(r'\b(qcp_(?:p_)?copy_\w+)\s*\(',code)))
                assert names,'no generated copy helpers'
                src=source(h,side,names);assert '#include "'+str(h)+'"' in src
                for name in names:
                    assert name+'(&b,&a)' in src and not re.search(r'#\s*define\s+'+name,src)
                    assert not re.search(r'\b(?:void|int)\s+'+name+r'\s*\(',src),'helper redefinition'
                label=kernel+'-'+side;(out/(label+'.c')).write_text(src)
                st['headers'][label]={'path':str(h),'sha256':K.sha(h),'names':names,'include_and_calls_checked':True}
                tasks.extend((label,side,opt) for opt in ['O0','O2'])
        def build(task):
            label,side,opt=task;cache=out/(label+'-'+opt+'-cache');env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(cache),ZIG_LOCAL_CACHE_DIR=str(cache))
            cmd=[str(K.ZIG),'cc','-target','aarch64-linux-musl' if side=='neon' else 'riscv64-linux-musl','-'+opt,
                 '-ffp-contract=off','-fno-fast-math','-fno-strict-aliasing','-static']
            if side=='rvv':cmd+=['-mcpu=baseline_rv64+v']
            run(cmd+[str(out/(label+'.c')),'-o',str(out/(label+'-'+opt))],'build-'+label+'-'+opt,env)
        with cf.ThreadPoolExecutor(max_workers=32) as pool:list(pool.map(build,tasks))
        tests=[(label,opt,config,cmd) for label,side,opt in tasks for config,cmd in K.configs(out/(label+'-'+opt),side).items()]
        def check(test):
            label,opt,config,cmd=test;return int(run(cmd,'run-'+label+'-'+opt+'-'+config).strip())
        with cf.ThreadPoolExecutor(max_workers=32) as pool:counts=list(pool.map(check,tests))
        assert all(n>0 for n in counts)
        for h in st['headers'].values():assert K.sha(pathlib.Path(h['path']))==h['sha256']
        st['configurations']=len(tests);st['lane_checks']=sum(counts);st['rc']=0;return 0
    except Exception as e:
        st['error']=repr(e);raise
    finally:
        st['seconds']=time.time()-start;(out/'status.json').write_text(json.dumps(st,indent=2)+'\n')
if __name__=='__main__':raise SystemExit(main())
