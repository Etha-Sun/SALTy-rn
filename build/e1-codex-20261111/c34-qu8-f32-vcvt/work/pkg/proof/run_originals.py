#!/usr/bin/env python3
import sys, subprocess, json, time, resource, shlex
from pathlib import Path
from paths import PKG,TOOLS
rd=Path(sys.argv[1]).resolve()
assert not rd.exists() or not any(rd.iterdir())
rd.mkdir(parents=True,exist_ok=True)
status=dict(passed=False,commands=[],whole_kernel_verified=False,argv=[sys.executable,*sys.argv])
def run(cmd,name,seconds=240):
    cmd=list(map(str,cmd)); start=time.monotonic()
    bounded=['timeout',str(seconds),'prlimit','--as='+str(8*2**30),'--',*cmd]
    with (rd/(name+'.log')).open('w') as f:
        import os
        env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
        p=subprocess.run(bounded,stdout=f,stderr=subprocess.STDOUT,env=env)
    status['commands'].append(dict(argv=bounded,command_line=shlex.join(bounded),rc=p.returncode,wall_seconds=time.monotonic()-start))
    assert p.returncode==0,(name,p.returncode)
    return rd/(name+'.log')
def nan(x): return x&0x7f800000==0x7f800000 and x&0x7fffff!=0
try:
    zig=TOOLS/'ziglang/zig'
    for isa in ('neon','rvv'):
        cmd=[zig,'cc','-target','aarch64-linux-musl' if isa=='neon' else 'riscv64-linux-musl','-O2','-static','-ffp-contract=off','-fno-fast-math']
        cmd+=['-DTEST_NEON'] if isa=='neon' else ['-mcpu=baseline+v']
        cmd += [PKG/'difftest/original.c','-o',rd/isa]
        run(cmd,'compile-'+isa)
    neon=run([TOOLS/'qemu-aarch64-static',rd/'neon'],'neon')
    a=[l.split() for l in neon.read_text().splitlines()]
    results={}
    for v in (128,256,512):
        file=run([TOOLS/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0',rd/'rvv'],'rvv-'+str(v))
        b=[l.split() for l in file.read_text().splitlines()]
        assert len(a)==len(b)==3276
        mismatches=[]; conditional=0; nan_only=0
        for x,y in zip(a,b):
            assert x[:4]==y[:4]
            assert len(x)==len(y)==4+int(x[3])
            diffs=[]
            for i,(u,w) in enumerate(zip(x[4:],y[4:])):
                u,w=int(u,16),int(w,16)
                if u!=w:
                    if nan(u) and nan(w): nan_only+=1
                    elif (u&0x7fffffff)==0 and (w&0x7fffffff)==0: pass
                    else: diffs.append(i)
            if 0<=int(x[1])<=255:
                assert not diffs,(v,x[:4],diffs[:5])
                conditional+=int(x[3])
            elif diffs:
                mismatches.append(dict(case=x[:4],lane=diffs[0],a=x[4+diffs[0]],b=y[4+diffs[0]]))
        assert mismatches[0]==dict(case=['0','256','3f800000','1'],lane=0,a='c3800000',b='00000000')
        results[str(v)]=dict(cases=len(a),conditional_lanes=conditional,nan_payload_only_lanes=nan_only,original_domain_mismatch_cases=len(mismatches),first_counterexample=mismatches[0])
    status.update(passed=True,results=results,observation='numeric equality or both NaN; zeros related',resource=resource.getrusage(resource.RUSAGE_CHILDREN)._asdict() if hasattr(resource.getrusage(resource.RUSAGE_CHILDREN),'_asdict') else {'maxrss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss})
finally:
    (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
