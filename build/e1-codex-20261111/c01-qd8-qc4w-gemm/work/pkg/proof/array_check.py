#!/usr/bin/env python3
"""Replay the reused full-to-undef array matching strategy and its checked proof."""
import argparse,json,pathlib,re,shutil,subprocess,sys
P=pathlib.Path(__file__).resolve().parents[1]
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True)
    a=ap.parse_args();assert a.jobs==32
    rd=a.run_dir.resolve();rd.mkdir(parents=True);l=json.loads((P/'ledger.json').read_text());root=pathlib.Path(l['tools']['repo_root'])
    env=root/'.local/qcp/env-exec.sh';flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    commands=[[env,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(P/'proof/c/Arrays/repair_array.strategies'),
               '--coq-output-dir='+str(rd),'--coq-logic-path=Qd8ArrayMatch']]
    lib=pathlib.Path(l['library']['path']);(rd/'NeonLib').mkdir();shutil.copy2(lib/'neon/NeonLib.v',rd/'NeonLib/NeonLib.v')
    prefix=['prlimit','--as=34359738368','--',env]+flags+['-Q',rd/'NeonLib','NeonLib']
    commands += [prefix+['NeonLib/NeonLib.v']]
    commands += [prefix+['-Q',rd,'Qd8ArrayMatch','-Q',rd/'NeonLib','NeonLib',f] for f in ['repair_array_strategy_goal.v','repair_array_strategy_proof.v']]
    st=dict(argv=[sys.executable]+sys.argv,jobs=a.jobs,passed=False,scope='thirteen checked array strategies including nested float-pointer normalization; not kernel proof',commands=[])
    try:
        for i,cmd in enumerate(commands):
            if i==2:shutil.copy2(P/'proof/coq/Arrays/repair_array_strategy_proof.v',rd/'repair_array_strategy_proof.v')
            r=subprocess.run(list(map(str,cmd)),cwd=rd,capture_output=True,timeout=1800)
            (rd/('command%d.log'%i)).write_bytes(r.stdout+r.stderr);st['commands'].append(dict(argv=list(map(str,cmd)),rc=r.returncode))
            assert r.returncode==0,r.stderr[-1000:]
        text=(rd/'command3.log').read_text()
        names=set(re.findall(r'^([A-Za-z_][A-Za-z_0-9.\']*)\s*:',text,re.M))-{'Axioms','Warning'}
        allowed={x.split('#')[0].strip() for x in (root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
        # QCP opens CNotation, so Coq prints these four model parameters unqualified.
        aliases={'sizeof_'+k+'_type':'CNotation.sizeof_'+k+'_type' for k in ['alias','enum','struct','union']}
        assert {aliases.get(x,x) for x in names}<=allowed,names
        assert text.count('Axioms:')+text.count('Closed under the global context')==13
        assert 'addr_of_arrow_field_inv' not in text
        st['assumptions']=sorted(names);st['passed']=True;print('PASS checked array matching strategy')
    finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
if __name__=='__main__':main()
