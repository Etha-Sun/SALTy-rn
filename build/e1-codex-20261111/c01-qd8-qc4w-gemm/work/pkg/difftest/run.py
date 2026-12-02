#!/usr/bin/env python3
"""Run verbatim A/Bopt on QEMU; --record creates the first frozen expectation.
Subsequent runs compare cex/expected.json byte for byte; never auto-update it.
"""
import argparse, concurrent.futures, hashlib, json, os, pathlib, random, struct, subprocess, sys

WORK = pathlib.Path(__file__).resolve().parents[1]
ROOT = pathlib.Path(os.environ.get('RVV_PTR_LOWER_REPO') or json.loads((WORK/'ledger.json').read_text())['tools']['repo_root'])
TOOLS = ROOT / 'research/sol-pipeline-comparison-20261030/tools'
X = ROOT / 'benchmark/XNNPACK'
SHA = lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
PIN = {'A-neon': '3a234e610298f7998ea073c3c75940beece0ad5d4f5506394465fd902a647b40',
       'Bopt-rvv': 'ce2ce80a9205768087b2474a2849ba29dcc4badd42b6f3a3d8f9a2d4edcd0f03'}
def bits(f): return struct.unpack('<I', struct.pack('<f', f))[0]
def js(x): return json.dumps(x, indent=2, sort_keys=True) + '\n'
def make_cases():
    cases = []
    def add(name, n=1, k=1, stride=64, inv=0x3f800000, lo=0xbf800000, hi=0x3f800000,
            bias=None, scale=None, seed=0, zero=True, nr=16, rawksum=None):
        r = random.Random(seed); kr=(k+1)&~1
        a = [0]*kr if zero else [r.randrange(-128,128) for _ in range(kr)]
        # Odd-depth padding is zero; models the packer padding convention.
        if k&1: a[k]=0
        zp=0 if zero else r.randrange(-128,128)
        weights=[[8]*kr if zero else [r.randrange(16) for _ in range(kr)] for _ in range(n)]
        if k&1:
            for row in weights: row[k]=8
        scales=[scale if scale is not None else bits(0.5 + (j%9)/8) for j in range(n)]
        biases=[bias if bias is not None else (0 if zero else bits((j%13-6)/16)) for j in range(n)]
        packed=bytearray()
        for nb in range(0,n,nr):
            count=min(n-nb,nr); sums=[0]*nr
            for j in range(count): sums[j]=(-16*sum(q-8 for q in weights[nb+j]))&0xffffffff
            if rawksum is not None: sums=[rawksum]*nr
            packed += struct.pack('<%dI'%nr,*sums)
            for d in range(0,kr,2):
                row=bytearray(nr)
                for j in range(count): row[j]=(weights[nb+j][d] | (weights[nb+j][d+1]<<4))^0x88
                packed+=row
            packed+=struct.pack('<%dI'%nr,*(scales[nb:nb+count]+[0]*(nr-count)))
            packed+=struct.pack('<%dI'%nr,*(biases[nb:nb+count]+[0]*(nr-count)))
        aa=bytes(v&255 for v in a)+bytes((-kr)%8)
        cases.append(dict(name=name,n=n,k=k,stride=stride,zp=zp,inv=inv,lo=lo,hi=hi,
                          a_hex=aa.hex(),w_hex=packed.hex(),packing_nr=nr,seed=seed,
                          ksum_override=rawksum))
    for n in (1,33):
        add('inv_qnan_n%d'%n,n=n,inv=0x7fc00000)
        add('bias_qnan_n%d'%n,n=n,bias=0x7fc12345)
        add('generated_nan_zero_times_inf_n%d'%n,n=n,inv=0x7f800000)
    add('lower_bound_qnan',lo=0x7fc00000)
    add('upper_bound_qnan',hi=0x7fc00000)
    add('both_bounds_qnan',lo=0x7fc00000,hi=0x7fc00000)
    add('bias_snan',bias=0x7f812345)
    add('scale_qnan',scale=0x7fc12345)
    for n in (1,2,3,4,7,8,15,16,17,31,32,33,47,48,63,64,65):
        for k in (1,2,3,4,6,7,8,9,16,17,33):
            for stride in (64,96):
                add('finite_n%d_k%d_s%d'%(n,k,stride),n=n,k=k,stride=stride,
                    lo=0xff800000,hi=0x7f800000,inv=bits(0.00390625),zero=False,seed=n*1000+k)
    # All-binary32 magnitudes, subnormals and signed zero, independent of NaN cases.
    for i,v in enumerate((0,0x80000000,1,0x80000001,0x00800000,0x7f7fffff,0xff7fffff)):
        add('finite_extreme_%d'%i,n=33,k=9,inv=v,zero=False,seed=123+i,
            lo=0xff800000,hi=0x7f800000)
    add('wrap32_raw_ksum',n=33,k=8,rawksum=0x7fffffff,zero=False,seed=12)
    # Controls: same logical data, incompatible NR32/64 packing (not A/B counterexamples).
    for nr in (16,32,64):
        add('layout_nr%d'%nr,n=33,k=9,nr=nr,zero=False,seed=222,lo=0xff800000,hi=0x7f800000)
    return cases

def emulator_command(argv):
    """Fix host process address layout; guest architecture and inputs are unchanged."""
    argv=list(map(str,argv))
    return ['/usr/bin/setarch','x86_64','-R']+argv if pathlib.Path(argv[0]).name.startswith('qemu-') else argv

def execute(argv, rd, tag, env=None, timeout=180):
    argv=emulator_command(argv)
    r=subprocess.run(list(map(str,argv)),capture_output=True,env=env,timeout=timeout)
    (rd/(tag+'.stdout')).write_bytes(r.stdout);(rd/(tag+'.stderr')).write_bytes(r.stderr)
    if r.returncode: raise RuntimeError('%s rc=%d: %s'%(tag,r.returncode,r.stderr[-2000:].decode(errors='replace')))
    return dict(argv=list(map(str,argv)),rc=r.returncode)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--run-dir',type=pathlib.Path,required=True);ap.add_argument('--record',action='store_true')
    ar=ap.parse_args();assert ar.jobs==32
    rd=ar.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True);assert not list(rd.iterdir()), 'run directory must be empty'
    status=dict(argv=sys.argv,jobs=ar.jobs,passed=False,phase='2a-execution-only',commands=[])
    try:
        for key,h in PIN.items(): assert SHA(WORK/('impl/qd8-f32-qc4w-gemm-minmax.'+key+'.c'))==h
        cases=make_cases()
        # Validate readable ranges before running the frozen kernels. No memory
        # range experiment is used; these are checks of the generated inputs.
        for c in cases:
            kr=(c['k']+1)//2*2;panels=(c['n']+15)//16
            assert len(bytes.fromhex(c['a_hex']))>=8*((kr+7)//8)
            assert len(bytes.fromhex(c['w_hex']))>=panels*(192+8*kr)
            assert c['n']<=16 or c['stride']%4==0
        (rd/'cases.json').write_text(js(cases))
        with (rd/'cases.bin').open('wb') as f:
            f.write(struct.pack('<I',len(cases)))
            for c in cases:
                a=bytes.fromhex(c['a_hex']);w=bytes.fromhex(c['w_hex'])
                f.write(struct.pack('<9I',c['n'],c['k'],c['stride'],c['zp']&0xffffffff,c['inv'],c['lo'],c['hi'],len(a),len(w)))
                f.write(a);f.write(w)
        env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zigcache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zigcache'))
        def build(pair):
            isa,opt=pair;tag=isa+'_'+opt
            cmd=[TOOLS/'ziglang/zig','cc','-target',('aarch64' if isa=='neon' else 'riscv64')+'-linux-musl',
                 '-'+opt,'-ffp-contract=off','-static','-I',X,'-I',X/'include','-I',ROOT/'tools/rvv_ptr_lower/stub-include']
            cmd+=['-DTEST_NEON=1'] if isa=='neon' else ['-mcpu=baseline_rv64+v']
            cmd += [WORK/'difftest/kernel.c','-o',rd/tag,'-lm']
            return execute(cmd,rd,'build_'+tag,env,300)
        with concurrent.futures.ThreadPoolExecutor(max_workers=ar.jobs) as ex:
            status['commands']+=list(ex.map(build,[(i,o) for i in ('neon','rvv') for o in ('O0','O2')]))
        configurations=[]
        for ver in ('7','11'):
            for opt in ('O0','O2'):
                for isa,vlen in [('neon',None)]+[('rvv',v) for v in (128,256,512)]:
                    name='%s%s_q%s_%s'%(isa,vlen or '',ver,opt)
                    q=TOOLS/(('qemu-aarch64-static' if isa=='neon' else 'qemu-riscv64-static') if ver=='7' else
                             'qemu-11.1.3-dl/x/usr/bin/qemu-'+('aarch64' if isa=='neon' else 'riscv64'))
                    cmd=[q]
                    if isa=='rvv':cmd+=['-cpu','rv64,v=true,vlen=%d,vext_spec=v1.0'%vlen]
                    cmd += [rd/(isa+'_'+opt),rd/'cases.bin',rd/(name+'.bin')]
                    configurations.append((name,cmd))
        def run(conf):return execute(conf[1],rd,conf[0],timeout=90)
        with concurrent.futures.ThreadPoolExecutor(max_workers=ar.jobs) as ex:
            status['commands']+=list(ex.map(run,configurations))
        outputs={}
        for name,_ in configurations:
            data=(rd/(name+'.bin')).read_bytes();pos=0;out=[]
            for c in cases:
                n,st=c['n'],c['stride']//4;slots=((n-1)//16)*st+(n-1)%16+1
                block=list(struct.unpack_from('<%dI'%(slots+32),data,pos));pos+=4*(slots+32)
                written={16+(j//16)*st+j%16 for j in range(n)}
                assert all(v==0x5a5a5a5a for j,v in enumerate(block) if j not in written), ('guard',name,c['name'])
                out.append([block[16+(j//16)*st+j%16] for j in range(n)])
            assert pos==len(data);outputs[name]=out
        baseline=outputs['neon_q7_O2'];nan=lambda x:x&0x7fffffff>0x7f800000
        relation=lambda x,y:x==y or (nan(x) and nan(y)) or ((x&0x7fffffff)==0 and (y&0x7fffffff)==0)
        mismatches={}
        for name,outs in outputs.items():
            mismatches[name]=[c['name'] for i,c in enumerate(cases) if not all(relation(x,y) for x,y in zip(baseline[i],outs[i]))]
        # Snapshot includes actual raw bits for named edge cases and all-output hashes.
        special=[i for i,c in enumerate(cases) if not c['name'].startswith('finite_')]
        expected=dict(schema='vekto-e1-qd8-cex-v1',cases_sha256=SHA(rd/'cases.bin'),
            inputs_sha256=PIN,harness_sha256=SHA(WORK/'difftest/kernel.c'),case_count=len(cases),
            output_sha256={name:SHA(rd/(name+'.bin')) for name,_ in configurations},
            mismatches=mismatches,edge_cases=[dict(input=cases[i],outputs={n:['%08x'%v for v in o[i]] for n,o in outputs.items()}) for i in special])
        (rd/'observed.json').write_text(js(expected));p=WORK/'cex/expected.json'
        if ar.record:
            assert not p.exists(),'refusing to overwrite expected.json'
            p.write_bytes((rd/'observed.json').read_bytes())
        else: assert p.read_bytes()==(rd/'observed.json').read_bytes(), 'expected.json differs'
        finite_bad={n:[c for c in cs if c.startswith('finite_') or c=='wrap32_raw_ksum'] for n,cs in mismatches.items()}
        assert not any(finite_bad.values()),finite_bad
        status.update(passed=True,case_count=len(cases),mismatches=mismatches,
                      source_sha256=PIN,tool_sha256={str(p):SHA(p) for p in [TOOLS/'ziglang/zig']+[cmd[0] for _,cmd in configurations]},
                      header_sha256={str(p.relative_to(ROOT)):SHA(p) for p in [X/'src/xnnpack/common.h',X/'src/xnnpack/math.h',X/'src/xnnpack/microparams.h']})
        print('PASS execution replay:',len(cases),'cases x',len(configurations),'configs; finite differences: 0')
        print('A/B mismatch names:',mismatches['rvv128_q7_O2'])
    finally:(rd/'status.json').write_text(js(status))
    return 0
if __name__=='__main__':sys.exit(main())
