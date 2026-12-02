"""Fresh hardware/list-model checks for every intrinsic used by both repaired bodies.
Uses the unified library's native harnesses and RVV generator; no local contracts.
The finite corpus is a differential check, not an ISA refinement proof.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import argparse,json,hashlib,re,subprocess,time,sys,types,importlib.util,shutil,os
sys.dont_write_bytecode=True

def run(pkg,rd,ledger,jobs=32):
    pkg,rd=Path(pkg),Path(rd);assert jobs==32 and(not rd.exists()or not any(rd.iterdir()));rd.mkdir(parents=True,exist_ok=True)
    lib=Path(ledger['library']['path']);pins=ledger['pinned_tools'];s=dict(partial=True,whole_kernel_verified=False,jobs=32,commands=[],profiles=[],intrinsics_checked=False)
    for x in pins.values():assert hashlib.sha256(Path(x['path']).read_bytes()).hexdigest()==x['sha256']
    for n,h in ledger['library']['files'].items():assert hashlib.sha256((lib/n).read_bytes()).hexdigest()==h
    sys.path.insert(0,str(pkg/'cex'));from run import TOOLS as native_tools
    TOOLS=dict(zig=native_tools/'ziglang/zig',a7=native_tools/'qemu-aarch64-static',r7=native_tools/'qemu-riscv64-static',a11=native_tools/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',r11=native_tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')
    tp=json.loads((pkg/'cex/tools.json').read_text())['sha256']
    for n,p in TOOLS.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==tp[n]
    def execute(label,cmd,inp=None,limit=120):
        t=time.monotonic()
        with(rd/(label+'.stdout')).open('w')as out,(rd/(label+'.stderr')).open('w')as err:
            with open(inp)if inp else open('/dev/null')as fi:
                try:q=subprocess.run(list(map(str,cmd)),cwd=rd,stdin=fi,stdout=out,stderr=err,timeout=limit,env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/"zig-global"),ZIG_LOCAL_CACHE_DIR=str(rd/"zig-local")));rc=q.returncode
                except subprocess.TimeoutExpired:rc=124
        s['commands'].append(dict(stdout_sha256=hashlib.sha256((rd/(label+'.stdout')).read_bytes()).hexdigest(),label=label,argv=list(map(str,cmd)),cwd=str(rd),returncode=rc,timeout_seconds=limit,seconds=time.monotonic()-t,input=str(inp)if inp else None))
        assert rc==0,(label,(rd/(label+'.stderr')).read_text()[-1200:]);return(rd/(label+'.stdout')).read_text()
    flags=json.loads(Path(pins['coq_flags']['path']).read_text())['flags']
    def coq(label,src,paths):
        fs=list(flags)
        for d,ns in paths:fs+=['-Q',str(d),ns]
        log=execute(label,[pins['env_exec']['path'],pins['prlimit']['path'],'--as=34359738368','--',*fs,src])
        if src.stem.startswith('Dt_'):
            assert 'Print Assumptions' in src.read_text()and not re.search(r'\b(?:Admitted|admit|Axiom|Abort)\b',src.read_text())
            allow=[x.split('#')[0].strip()for x in(pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
            axs=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
            assert 'addr_of_arrow_field_inv'not in log and not[n for n in axs if not any(a and(n==a or a.endswith('.'+n))for a in allow)]
        return log
    def zl(xs):return'['+';'.join(map(str,xs))+']'
    def sample(rows):
        # 64 distributed cases per used operation, plus every observed lane/offset parameter.
        ix={0,len(rows)-1,*[i*len(rows)//64 for i in range(min(64,len(rows)))]};seen=set()
        for i,(p,_)in enumerate(rows):
            key=tuple(p[:2])
            if key not in seen:ix.add(i);seen.add(key)
        return[rows[i]for i in sorted(ix)]
    try:
        nd=rd/'neon';nd.mkdir();shutil.copyfile(lib/'neon/NeonLib.v',nd/'NeonLib.v')
        coq('neon-model',nd/'NeonLib.v',[(nd,'NeonLib')])
        src=(pkg/'variants/f32-maxpool.A_fixed-neon.c').read_text();needed=set(re.findall(r'\b(v\w+_f32)\s*\(',src));needed.add('vld1q_f32_mix')
        for opt in ['O0','O2']:
            execute('neon-build-'+opt,[TOOLS['zig'],'cc','-target','aarch64-linux-musl','-'+opt,'-static','-fno-fast-math','-ffp-contract=off',lib/'neon/difftest/neon_dt.c','-o',nd/opt])
        files=[]
        for op in sorted(needed):
            logs=[execute('neon-'+op+'-'+opt+'-'+q,[TOOLS[q],nd/opt,'64',op])for opt in ['O0','O2']for q in ['a7','a11']]
            assert len(set(logs))==1 and logs[0].splitlines()[0]=='FPCR 0'
            rows=[]
            for line in logs[0].splitlines()[1:]:
                a,b=line.split('|');t=a.split();assert t[0]==op;rows.append(([int(x)for x in t[1:]],[int(x)for x in b.split()]))
            assert rows;checks=[]
            for p,o in sample(rows):
                lane=p[0];a=p[1:]
                if op in ['vmaxq_f32','vminq_f32']:
                    assert o[:4]==o[4:];expr='n_'+op+' '+zl(a[:4])+' '+zl(a[4:]);o=o[:4]
                elif op=='vdupq_n_f32':expr='n_vdupq_n_f32(of32 '+str(a[0])+')'
                elif op in ['vget_low_f32','vget_high_f32']:expr='n_'+op+' '+zl(a)
                elif op=='vld1q_f32':
                    off=a[0];expr='n_vld1q_f32(map of32 '+zl(a[1:][off:off+4])+')'
                elif op=='vld1q_f32_mix':
                    off,mask=a[:2];cells=['Some(of32 '+str(v)+')'if(mask>>(off+j))&1 else'None'for j,v in enumerate(a[2:][off:off+4])]
                    checks.append('relb_ld1q_mix 0 ['+';'.join(cells)+'] '+zl(o));continue
                elif op in ['vst1q_f32','vst1_f32','vst1_lane_f32']:
                    off=a[0];vs=a[1:];n=4 if op=='vst1q_f32'else 2 if op=='vst1_f32'else 1
                    assert all(x==1431655765 for x in o[:off]+o[off+n:]);o=o[off:off+n]
                    expr='map bits32(n_'+op+' '+zl(vs)+(' '+str(lane)if op=='vst1_lane_f32'else'')+')'
                else:raise AssertionError(op)
                checks.append('list_Z_eqb ('+expr+') '+zl(o))
            # Explicit boolean comparator avoids floating equality assumptions.
            text='From Coq Require Import ZArith List Bool.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nFrom NeonLib Require Import NeonLib.\nImport ListNotations Snaive_C_Rules64.\nLocal Open Scope Z_scope.\nFixpoint list_Z_eqb(a b:list Z):bool:=match a,b with [],[]=>true|x::a,y::b=>andb(Z.eqb x y)(list_Z_eqb a b)|_,_=>false end.\n'
            text+='Lemma checked_'+op+':forallb (fun b=>b) ['+';\n'.join(checks)+']=true.\nProof. vm_compute;reflexivity. Qed.\nPrint Assumptions checked_'+op+'.\n'
            f=nd/('Dt_'+op+'.v');f.write_text(text);files.append((op,f,len(rows),len(checks)))
        with ThreadPoolExecutor(max_workers=32)as pool:
            for f in as_completed([pool.submit(coq,'neon-check-'+op,path,[(nd,'NeonLib')])for op,path,_,_ in files]):f.result()
        s['profiles'].append(dict(isa='neon',operations={op:dict(hardware_cases=n,coq_cases=m)for op,_,n,m in files},O0_O2_and_two_qemus_equal=True))
        # Adapt only the generator's missing inventory lookup to exact pinned header declarations.
        # The generated native harness and model/checker functions remain library code.
        wrapper=lambda n:n if n.startswith('__riscv_vsetvl')else n.replace('__riscv_','qcp_p_')
        b=(pkg/'impl/f32-maxpool.Bopt-rvv.c').read_text();rvneeded={wrapper(n)for n in re.findall(r'\b(__riscv_\w+)\s*\(',b)}
        hdr=(lib/'rvv/rvv_contracts_vlen128.h').read_text();sigs={n:re.search(r'^(?:void|size_t) '+n+r'\([^\n]+\)$',hdr,re.M).group()for n in rvneeded}
        gd=lib/'rvv/difftest';mod=types.ModuleType('gen_difftest');mod.__file__=str(gd/'gen_difftest.py');mod.SIGS=sigs
        code=(gd/'gen_difftest.py').read_text();old="SIGS = load_sigs(os.path.join(HERE, '..', '..', '..', 'inventory.json'))";assert code.count(old)==1;code=code.replace(old,'# SIGS supplied by exact canonical declaration extraction')
        exec(compile(code,str(gd/'gen_difftest.py'),'exec'),mod.__dict__);mod.OPS={n:mod.OPS[n]for n in rvneeded};sys.modules['gen_difftest']=mod
        spec=importlib.util.spec_from_file_location('c05_gen_coq',gd/'gen_coq.py');gc=importlib.util.module_from_spec(spec);spec.loader.exec_module(gc)
        rvsrc=rd/'generated-rvv-dt.c';rvsrc.write_text(mod.gen_c())
        binary=rd/'rvv-dt';execute('rvv-build',[TOOLS['zig'],'cc','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d+c+v','-O2','-static','-fno-fast-math','-ffp-contract=off',rvsrc,'-o',binary])
        for v in [128,256,512]:
            vd=rd/('rvv'+str(v));vd.mkdir();allcases=mod.make_cases(v,20261112);by={n:[]for n in rvneeded}
            for c in allcases:by[c['op']].append(c)
            cases=[]
            for n,rows in sorted(by.items()):
                indices={0,len(rows)-1,*[i*len(rows)//48 for i in range(min(48,len(rows)))]};seen=set()
                for i,c in enumerate(rows):
                    k=c.get('vl',c.get('avl'))
                    if k not in seen:seen.add(k);indices.add(i)
                cases += [rows[i]for i in sorted(indices)]
            inp=vd/'cases.txt';inp.write_text('\n'.join(mod.case_line(c)for c in cases)+'\n');cpu='rv64,v=true,vlen='+str(v)+',vext_spec=v1.0'
            outs=[execute('rvv'+str(v)+'-'+q+('-ta1'if suffix else''),[TOOLS[q],'-cpu',cpu+suffix,binary],inp)for q,suffix in [('r7',''),('r11',''),('r7',',rvv_ta_all_1s=true,rvv_ma_all_1s=true')]]
            assert outs[0]==outs[1];parsed=[[list(map(int,line.split()[1:]))for line in o.splitlines()]for o in outs];assert all(len(o)==len(cases)for o in parsed)
            coqdir=vd/'coq';coqdir.mkdir();shutil.copyfile(lib/'rvv/RvvModel.v',coqdir/'RvvModel.v');shutil.copyfile(lib/'rvv/DiffLib.v',coqdir/'DiffLib.v')
            coq('rvv'+str(v)+'-model',coqdir/'RvvModel.v',[(coqdir,'VektoRvv')]);coq('rvv'+str(v)+'-difflib',coqdir/'DiffLib.v',[(coqdir,'VektoRvv')])
            files=[];counts={}
            for n in sorted(rvneeded):
                cs=[];observed=[]
                for i,c in enumerate(cases):
                    if c['op']!=n:continue
                    o=parsed[0][i];ta=parsed[2][i];shape=mod.OPS[n]['shape'];k=c.get('vl',len(o))if shape not in ['whole','store','vsetvl']else len(o)
                    assert o[:k]==ta[:k];cs.append(c);observed.append([o[1]]if shape=='vsetvl'else o)
                text,cnt=gc.op_file(n,v,cs,observed);f=coqdir/('Dt_'+n+'.v');f.write_text(text+'\nPrint Assumptions ok.\n');files.append((n,f));counts[n]=cnt
            with ThreadPoolExecutor(max_workers=32)as pool:
                for f in as_completed([pool.submit(coq,'rvv'+str(v)+'-check-'+n,path,[(coqdir,'VektoRvv')])for n,path in files]):f.result()
            s['profiles'].append(dict(isa='rvv',VLEN=v,operations=counts,qemu72_1113_equal=True,defined_lanes_both_tail_policies_equal=True))
        s['intrinsics_checked']=True;return s
    finally:(rd/'status.json').write_text(json.dumps(s,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=32);a=p.parse_args();pkg=Path(__file__).resolve().parents[1];run(pkg,a.run_dir.resolve(),__import__('paths').ledger(pkg),a.jobs);raise SystemExit(3)
