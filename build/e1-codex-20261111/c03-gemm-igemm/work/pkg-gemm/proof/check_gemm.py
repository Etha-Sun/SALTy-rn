#!/usr/bin/env python3
"""Standalone GEMM generation binding; incomplete proof closure returns 3."""
import argparse,hashlib,json,re,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--execute',action='store_true')
    ap.add_argument('--vl-context',action='store_true')
    ap.add_argument('--regenerate-vl-context',action='store_true')
    ap.add_argument('--supervisor-long',action='store_true')
    ap.add_argument('--vlen',type=int,choices=[128,256,512])
    ap.add_argument('--qcp-seconds',type=int,default=43200)
    a=ap.parse_args();assert a.jobs==32 and 0<a.qcp_seconds<=86400
    assert not a.regenerate_vl_context or (a.vl_context and a.supervisor_long)
    D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);start=time.monotonic()
    st=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=1,partial=True,formal_complete=False,passed=False,
            scope='original NEON/Bopt GEMM R58 at VLEN 128/256/512 under C-017b/C-018',
            main_result='original kernels are not bitwise equivalent: preserved NaN-bit counterexample',commands=[],components={},blocked=[])
    def save():
        st['seconds']=time.monotonic()-start;t=D/'status.tmp';t.write_text(json.dumps(st,indent=2)+'\n');t.replace(D/'status.json')
    save()
    def run(name,script,args=(),expected=3,limit=600):
        cmd=[sys.executable,str(P/script),'--jobs','32','--run-dir',str(D/name),*map(str,args)];t=time.monotonic()
        with (D/(name+'.log')).open('w')as log:
            r=subprocess.run(['/usr/bin/timeout','--kill-after=10',str(limit),*cmd],stdout=log,stderr=subprocess.STDOUT,timeout=limit+30)
        st['commands'].append(dict(argv=cmd,rc=r.returncode,expected_rc=expected,seconds=time.monotonic()-t,outer_timeout_seconds=limit))
        st['components'][name]=r.returncode==expected;save();assert r.returncode==expected,(name,r.returncode)
    try:
        L=json.loads((P/'ledger.json').read_text());assert all(sha(Path(f))==h for f,h in L['external_tools'].items());st['inherited_ledger_sha256']=sha(P/'ledger.json')
        if a.vl_context:
            from gemm_vl_context import execute
            return execute(P,D,a,st,save)
        B=P/'proof/reuse-rvv-gemm/r58-192';M=json.loads((B/'manifest.json').read_text());assert M['qcp_exception']['memory_gib']==192
        run('r58-lowering','proof/prepare_gemm_r58_original.py',expected=0)
        st['generation_binding']={}
        for v,g in M['generations'].items():
            assert sha(B/g['goal_source'])==g['goal_sha256'] and sha(B/g['unit_source'])==g['unit_sha256']
            raw=(B/g['goal_source']).read_text();assert re.findall(r'^Axiom proof_of_(test_rvv_\w+) :',raw,re.M)==g['fields'] and len(g['fields'])==2833
            e=json.loads((B/f'raw/{v}/execution-status.json.txt').read_text());n=json.loads((B/f'raw/{v}/generation-status.json.txt').read_text())
            assert n['qcp_rc']==0 and not n['running'] and n['unit_sha256']==g['unit_sha256']
            assert e['qcp_memory_bytes']==192*1024**3 and '--as='+str(192*1024**3)in e['qcp_argv']
            run('b'+v+'-unit','proof/prepare_rvv_units.py',['--vlen',v,'--lowering-dir',D/'r58-lowering','--do-while-normalise','--memory-gib','64'])
            assert sha(D/('b'+v+'-unit/unit.c'))==g['unit_sha256']
            st['generation_binding'][v]=dict(unit_sha256=g['unit_sha256'],goal_sha256=g['goal_sha256'],native_fields=len(g['fields']),qcp_rc=0,qcp_memory_gib=192,
                policy='supervisor-generated raw goal reused after hashing and fresh strict lowering/prepared-unit identity; no proof validity inherited')
            st['components']['binding'+v]=True;save()
        st['qcp_192gib_exception_recorded']=True
        blocker=P/'proof/gemm-generation-blocker/manifest.json'
        if blocker.exists():
            c=json.loads(blocker.read_text())
            assert c['positive_field_credits']==0 and c['all_countermodels_audited']
            assert c['assumptions_allowlist_sha256']==sha(P/'proof/assumptions-allowlist.txt')
            assert all(sha(P/f)==h for f,h in c['files'].items())
            assert all(all(g[k]==M['generations'][v][k] for k in g) for v,g in c['generation_binding'].items())
            st['refuted_generated_fields']=c['audited']
            st['components']['archived_countermodel_identity']=True
        if not a.execute:st['blocked']=['preflight only; complete A/B actual proofs, public pairing and runtime gate must pass before rc0']
        else:st['blocked']=['GEMM proof/caller closure has not yet been archived; execution cannot claim a complete result']
        if st.get('refuted_generated_fields'):
            st['blocked'].append('12 generated which_implies fields are refuted with exact native types and STANDARD assumptions; their missing internal vl range context requires reviewed regeneration before full closure')
        st['rc']=3;save();return 3
    except Exception as ex:st['error']=repr(ex);save();raise
if __name__=='__main__':sys.exit(main())
