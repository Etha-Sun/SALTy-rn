#!/usr/bin/env python3
"""Fresh complete replay: original counterexamples and C-017b original kernel equivalence."""
import argparse, hashlib, json, os, pathlib, re, struct, subprocess, sys, time, traceback

PKG=pathlib.Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args()
    rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True)
    if list(rd.iterdir()):ap.error('run-dir must be empty')
    started_all=time.monotonic()
    st=dict(argv=[sys.executable]+sys.argv,command_line=' '.join([sys.executable]+sys.argv),
            cwd=os.getcwd(),jobs=a.jobs,partial=True,passed=False,rc=1,gates=[],
            checker_sha256=sha(pathlib.Path(__file__).resolve()))
    def save():
        (rd/'status.tmp').write_text(json.dumps(st,indent=2,ensure_ascii=False)+'\n');(rd/'status.tmp').replace(rd/'status.json')
    def gate(n,ok,detail=''):
        st['gates'].append(dict(name=n,passed=bool(ok),detail=detail))
        save()
        if not ok:raise RuntimeError(n+': '+detail)
    def run(name,cmd,timeout=300):
        started=time.monotonic();st['active_gate']=name;save()
        r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=timeout,
                         env=dict(os.environ,RVV_PTR_LOWER_REPO=ledger['tools']['repo_root']))
        (rd/(name+'.stdout')).write_bytes(r.stdout);(rd/(name+'.stderr')).write_bytes(r.stderr)
        st.setdefault('commands',[]).append(dict(argv=list(map(str,cmd)),rc=r.returncode,elapsed=time.monotonic()-started,timeout=timeout))
        if r.returncode==3:st['rc']=3;raise RuntimeError(name+': partial child run (rc=3)')
        gate(name,r.returncode==0,r.stderr[-500:].decode(errors='replace'))
    try:
        ledger_bytes=(PKG/'ledger.json').read_bytes()
        (rd/'ledger.snapshot.json').write_bytes(ledger_bytes)
        st['ledger_sha256']=hashlib.sha256(ledger_bytes).hexdigest()
        ledger=json.loads(ledger_bytes)
        st['missing']=ledger['missing'];gate('jobs policy',a.jobs==32)
        gate('complete proof inventory declared',ledger['complete'] is True and not ledger['missing'])
        gate('floating point build profile',ledger['environment']['compile_flags']==['-ffp-contract=off','-static'])
        for f,h in ledger['pinned_files'].items():gate('identity '+f,sha(PKG/f)==h)
        for f,h in ledger['external_files'].items():gate('external identity '+f,sha(pathlib.Path(f))==h)
        lib=pathlib.Path(ledger['library']['path'])
        gate('v1.6.2 SHA256SUMS',ledger['library']['version']=='1.6.2' and sha(lib/'SHA256SUMS')==ledger['library']['manifest_sha256'])
        bad=[];n=0
        for line in (lib/'SHA256SUMS').read_text().splitlines():
            h,f=line.split(maxsplit=1);p=lib/f.lstrip('*');n+=1
            if not p.is_file() or sha(p)!=h:bad.append(f)
        gate('shared library integrity',not bad,'entries=%d; bad=%s'%(n,bad))
        tool=PKG/'tools/rvv_ptr_lower/rvv_ptr_lower.py'
        run('lower-rvv',[sys.executable,tool,PKG/'impl/qd8-f32-qc4w-gemm-minmax.Bopt-rvv.c',
                         '--isa','rvv','--out-dir',rd/'lowered'])
        name='qd8-f32-qc4w-gemm-minmax.Bopt-rvv.lowered.c'
        gate('lowering matches pinned output',(rd/'lowered'/name).read_bytes()==(PKG/'proof/lowered/rvv'/name).read_bytes())
        text=(rd/'lowered'/name).read_text()
        text=re.sub(r'/\*.*?\*/|//[^\n]*','',text,flags=re.S)
        used=set(re.findall(r'\b((?:qcp_p_|__riscv_vsetvl_)\w+)\s*\(',text))
        for v in (128,256,512):
            hdr=(lib/f'rvv/rvv_contracts_vlen{v}.h').read_text()
            missing=sorted(f for f in used if not re.search(r'\b'+re.escape(f)+r'\s*\(',hdr))
            gate('RVV contract name coverage VLEN%d'%v,not missing,str(missing))
        run('neon-xc',[sys.executable,PKG/'proof/neon_lower.py','--run-dir',rd/'neon-xc'])
        for generated,pinned in [(rd/'lowered',PKG/'proof/lowered/rvv'),(rd/'neon-xc/lowered',PKG/'proof/lowered/neon')]:
            for f in pinned.glob('*.h'):gate('generated header '+str(f.relative_to(PKG)),(generated/f.name).read_bytes()==f.read_bytes())
        gate('NEON normalization matches pinned output',(rd/'neon-xc/lowered/unit.normalized.c').read_bytes()==(PKG/'proof/lowered/neon/unit.normalized.c').read_bytes())
        run('coq-models',[sys.executable,PKG/'proof/model_check.py','--jobs','32','--run-dir',rd/'models'],7200)
        run('array-strategy',[sys.executable,PKG/'proof/array_check.py','--jobs','32','--run-dir',rd/'array-strategy'],3600)
        run('original-kernel-replay',[sys.executable,PKG/'difftest/run.py','--jobs','32','--run-dir',rd/'native'],600)
        gate('sealed phase2a expected bytes',(rd/'native/observed.json').read_bytes()==(PKG/'cex/expected.json').read_bytes())
        # Reuse the original compiled binaries on the additional finite-domain input.
        ce=json.loads((PKG/'cex/finite-domain.json').read_text())
        inp=rd/'finite-domain.bin'
        inp.write_bytes(struct.pack('<I9I',1,*ce['input_header'])+bytes.fromhex(ce['a_hex'])+bytes.fromhex(ce['w_hex']))
        ns=json.loads((rd/'native/status.json').read_text())
        gate('fixed host emulator layout',ledger['environment']['host_emulator_launcher']==['/usr/bin/setarch','x86_64','-R'] and all(row['argv'][:3]==ledger['environment']['host_emulator_launcher'] for row in ns['commands'][4:]))
        gate('actual native floating point compile flags',all(all(flag in row['argv'] for flag in ledger['environment']['compile_flags']) for row in ns['commands'][:4]))
        for i,command in enumerate(ns['commands'][4:]):
            cmd=command['argv'][:];out=rd/('finite-%d.bin'%i);cmd[-2:]=[str(inp),str(out)]
            run('finite-domain-%d'%i,cmd,90)
            cells=struct.unpack('<33I',out.read_bytes())
            want=0x7fc00000 if '/neon_' in cmd[-3] else 0xbf800000
            gate('finite-domain output and guards %d'%i,cells[16]==want and
                 all(x==0x5a5a5a5a for x in cells[:16]+cells[17:]),'%08x'%cells[16])
        run('helpers-vc',[sys.executable,PKG/'proof/helpers_vc.py','--jobs','32','--run-dir',rd/'helpers-vc'],5400)
        # Every proof and native artifact below is produced in this fresh run-dir.
        for name,script in [('neon-generation','neon_generate.py'),('rvv-generation','rvv_generate.py')]:
            run(name,[sys.executable,PKG/'proof'/script,'--jobs','32','--run-dir',rd/name],900)
        run('caller',[sys.executable,PKG/'proof/caller_vc.py','--jobs','32','--prepared-models',rd/'models','--run-dir',rd/'caller'],5400)
        run('copy-native',[sys.executable,PKG/'difftest/copy_run.py','--jobs','32','--native-dir',rd/'native','--run-dir',rd/'copy-native'],900)
        run('native-model',[sys.executable,PKG/'proof/native_model.py','--jobs','32','--model-dir',rd/'models','--native-dir',rd/'native','--run-dir',rd/'native-model'],5400)
        for isa in ['neon','rvv']:
            run(isa+'-body',[sys.executable,PKG/('proof/'+isa+'_vc.py'),'--jobs','32','--field-timeout','1800','--model-dir',rd/'models','--array-dir',rd/'array-strategy','--generation-dir',rd/(isa+'-generation'),'--run-dir',rd/(isa+'-body')],10800)
        run('final-certificate',[sys.executable,PKG/'proof/final_gate.py','--jobs','32','--run-dir',rd/'certificate',
             '--models',rd/'models','--arrays',rd/'array-strategy','--neon-generation',rd/'neon-generation',
             '--rvv-generation',rd/'rvv-generation','--caller',rd/'caller','--native',rd/'native',
             '--copy-native',rd/'copy-native','--native-model',rd/'native-model',
             '--helpers',rd/'helpers-vc','--neon-body',rd/'neon-body','--rvv-body',rd/'rvv-body'],1800)
        for f,h in ledger['pinned_files'].items():gate('final identity '+f,sha(PKG/f)==h)
        for f,h in ledger['external_files'].items():gate('final external identity '+f,sha(pathlib.Path(f))==h)
        gate('final canonical manifest identity',sha(lib/'SHA256SUMS')==ledger['library']['manifest_sha256'])
        for line in (lib/'SHA256SUMS').read_text().splitlines():
            h,f=line.split(maxsplit=1);gate('final canonical identity '+f,sha(lib/f.lstrip('*'))==h)
        gate('ledger unchanged',(PKG/'ledger.json').read_bytes()==ledger_bytes)
        st.update(rc=0,partial=False,passed=True,missing=[],verdict='PASS: original A/Bopt counterexamples replayed; original A equivalent to original Bopt under [VEKTO-C-017b] for VLEN 128/256/512')
        st.pop('active_gate',None);print(st['verdict'])
    except Exception as e:
        st['verdict']=str(e);st['rc']=3 if st['rc']==3 else 1
        (rd/'exception.txt').write_text(traceback.format_exc());print(st['verdict'],file=sys.stderr)
    finally:
        st['elapsed']=time.monotonic()-started_all;save()
    return st['rc']
if __name__=='__main__':sys.exit(main())
