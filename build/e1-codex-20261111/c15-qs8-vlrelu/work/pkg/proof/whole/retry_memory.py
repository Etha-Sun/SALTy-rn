"""Retry only failed fields after inspecting and changing the proof method."""
from pathlib import Path
import concurrent.futures
import json
import re
import resource
import subprocess
import sys
import time


def retry(previous, out):
    previous=Path(previous).resolve();out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=False)
    commands=json.loads((previous/'commands.json').read_text())
    failures=set(json.loads((previous/'summary.json').read_text())['failed'])
    selected=[c for c in commands if c['file']in failures and 'partial_solve' in c['goal']]
    records=[]
    def one(c):
        old=Path(c['file']);source=out/old.name
        text=old.read_text().replace('Model MemoryFacts SemanticFacts ListFacts.','Model MemoryFacts SemanticFacts ListFacts FastApply.');name,goal=re.search(r'Lemma (\w+) : (\w+)\.',text).groups()
        profile=old.stem.split('_')[0]
        types=['Qlr.Model.UndefStructPred'+n for n in [
            'int16x8_t','uint16x8_t','int8x8_t','uint16x4_t','uint32x2_t']]
        if profile.startswith('rvv'):
            types+=['Qlr.RvvTypes'+profile[3:]+'.UndefStructPred'+n for n in [
                'vint16m8_t','vint8m4_t','vbool2_t']]
        unfold=re.search(r'Proof\. unfold (.*?);',text).group(1)
        tactic=('intros; try subst batch; '
            'repeat match goal with H:Z.land _ _ = _ |- _ => progress (vm_compute in H) | H:Z.land _ _ <> _ |- _ => progress(vm_compute in H) end; '
            'try contradiction; try discriminate; repeat rewrite local_alias_addr; '+
            'cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; '+
            'repeat rewrite Z.sub_diag; repeat rewrite Z.sub_0_r; '+
            'repeat rewrite qlr_values_zero; repeat rewrite qlr_bits_zero; '+
            'repeat rewrite CharArray.full_empty; repeat rewrite CharArray.undef_full_empty; '+
            'repeat rewrite UCharArray.undef_full_empty; '+
            'char_width; pre_process_default; forget_rhs; entailer!')
        text=re.sub(r'Proof\..*?Qed\.',
            'Proof. unfold '+unfold+', '+', '.join(types)+'; '+tactic+'. Qed.',text,flags=re.S)
        source.write_text(text)
        argv=c['argv'][:-1]+[str(source)]
        def limits():resource.setrlimit(resource.RLIMIT_AS,(16*2**30,16*2**30))
        start=time.time()
        try:
            p=subprocess.run(argv,cwd=out,capture_output=True,text=True,timeout=180,preexec_fn=limits)
            rc=p.returncode;log=p.stdout+p.stderr
        except subprocess.TimeoutExpired:
            rc=124;log='coqc outer timeout\n'
        source.with_suffix('.log').write_text(log)
        r=dict(file=str(source),original=str(old),goal=goal,argv=argv,cwd=str(out),rc=rc,seconds=time.time()-start)
        records.append(r)
        return r
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=32)as pool:
            fs=[pool.submit(one,c)for c in selected]
            for i,f in enumerate(fs):
                r=f.result()
                if i%32==0:print(i,len(fs),'last_rc',r['rc'],flush=True)
        summary=dict(total=len(records),passed=sum(r['rc']==0 for r in records),failed=[r['file']for r in records if r['rc']])
        (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
        return summary
    finally:
        (out/'commands.json').write_text(json.dumps(records,indent=2)+'\n')


if __name__=='__main__':
    r=retry(sys.argv[1],sys.argv[2]);print({k:v for k,v in r.items()if k!='failed'})
