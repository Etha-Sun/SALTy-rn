#!/usr/bin/env python3
"""Fresh, bounded compilation of reusable models; no kernel-proof claim."""
import argparse, concurrent.futures, json, pathlib, re, shutil, subprocess, sys
P=pathlib.Path(__file__).resolve().parents[1]
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True)
    a=ap.parse_args();assert a.jobs==32
    rd=a.run_dir.resolve();rd.mkdir(parents=True);l=json.loads((P/'ledger.json').read_text())
    root=pathlib.Path(l['tools']['repo_root']);lib=pathlib.Path(l['library']['path'])
    for d in ['Qd8Phase','QC4W','VektoRvv','NeonLib']:(rd/d).mkdir()
    for f in ['Qd8Phase/IntegerFold.v','QC4W/NibbleModel.v','ClampExamples.v','IntegerBridge.v','FloatOrder.v','FloatBridge.v','DecodeBridge.v','NormalizeBridge.v','ObservationFacts.v','ClassifyBridge.v','FmaNanBridge.v','FmaFiniteBridge.v','FmaInfiniteBridge.v','FmaBridge.v','CompareBridge.v','ClampBridge.v','ObservationBridge.v','FmaSwapBridge.v','PipelineBridge.v','PrefetchSchedule.v','KernelRecipe.v','StrideOverlapAnalysis.v','StridedOutput.v','PackedModel.v','NoNanTrace.v','MixedLoadBridge.v','VectorModel.v','KernelMemory.v','KernelArithmetic.v','KernelStep.v','KernelInput.v','KernelMachine.v','KernelLayout.v','KernelVectors.v','KernelNeon.v','KernelInit.v','KernelUpdate.v','KernelControl.v','KernelNeonFloat.v','KernelNeonInteger.v','KernelTailBits.v','KernelNeonStep.v','KernelNeonUnroll.v','KernelNeonObserve.v','KernelNeonTailObserve.v']:shutil.copy2(P/'proof/coq'/f,rd/f)
    shutil.copy2(P/'spec/observation.v',rd/'Observation.v')
    shutil.copy2(lib/'rvv/RvvModel.v',rd/'VektoRvv/RvvModel.v')
    shutil.copy2(lib/'rvv/RvvNan.v',rd/'VektoRvv/RvvNan.v')
    shutil.copy2(lib/'neon/NeonLib.v',rd/'NeonLib/NeonLib.v')
    shutil.copy2(lib/'neon/NeonLibFacts.v',rd/'NeonLib/NeonLibFacts.v')
    flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    base=['prlimit','--as=34359738368','--',str(root/'.local/qcp/env-exec.sh')]+flags
    for d in ['Qd8Phase','QC4W','VektoRvv','NeonLib']:base+=['-Q',str(rd/d),d]
    status=dict(argv=[sys.executable]+sys.argv,jobs=a.jobs,scope='models-only; kernel proofs absent',passed=False,commands=[])
    def compile(f):
        cmd=base+[f];r=subprocess.run(cmd,cwd=rd,capture_output=True,timeout=1800)
        (rd/(f.replace('/','-')+'.log')).write_bytes(r.stdout+r.stderr)
        return dict(argv=cmd,rc=r.returncode,file=f)
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
            rs=list(ex.map(compile,['Qd8Phase/IntegerFold.v','VektoRvv/RvvModel.v','NeonLib/NeonLib.v']))
        status['commands']+=rs;assert all(r['rc']==0 for r in rs),[(r['file'],r['rc']) for r in rs]
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
            rs=list(ex.map(compile,['QC4W/NibbleModel.v','ClampExamples.v','Observation.v','IntegerBridge.v','NeonLib/NeonLibFacts.v']))
        status['commands']+=rs;assert all(r['rc']==0 for r in rs),[(r['file'],r['rc']) for r in rs]
        stages=[['VektoRvv/RvvNan.v','NormalizeBridge.v','ObservationFacts.v','PrefetchSchedule.v'],
                ['FloatBridge.v','FloatOrder.v'],['DecodeBridge.v'],
                ['ClassifyBridge.v','FmaNanBridge.v','FmaFiniteBridge.v'],
                ['FmaInfiniteBridge.v','CompareBridge.v'],['FmaBridge.v','ClampBridge.v','ObservationBridge.v'],['FmaSwapBridge.v'],['PipelineBridge.v'],['KernelRecipe.v','StrideOverlapAnalysis.v','StridedOutput.v'],['PackedModel.v'],['NoNanTrace.v'],['VectorModel.v'],['MixedLoadBridge.v'],['KernelMemory.v','KernelArithmetic.v','KernelStep.v','KernelInput.v'],['KernelMachine.v'],['KernelLayout.v'],['KernelVectors.v'],['KernelNeon.v','KernelInit.v'],['KernelUpdate.v'],['KernelControl.v','KernelNeonFloat.v','KernelNeonInteger.v','KernelTailBits.v'],['KernelNeonStep.v'],['KernelNeonUnroll.v'],['KernelNeonObserve.v'],['KernelNeonTailObserve.v']]
        for stage in stages:
            with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
                rs=list(ex.map(compile,stage))
            status['commands']+=rs
            assert all(r['rc']==0 for r in rs),[(r['file'],r['rc']) for r in rs]
        allowfile=root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt'
        allowed={line.split('#')[0].strip() for line in allowfile.read_text().splitlines() if line.split('#')[0].strip()}
        reports=(rd/'ClampExamples.v.log').read_text()
        axioms=set(re.findall(r'^([A-Za-z_][A-Za-z_0-9.\']*)\s*:',reports,re.M))-{'Axioms'}
        assert reports.count('Axioms:')+reports.count('Closed under the global context')==10
        assert axioms<=allowed,sorted(axioms-allowed)
        assert 'addr_of_arrow_field_inv' not in reports
        status['clamp_example_assumptions']=sorted(axioms)
        for f in ['IntegerBridge.v','FloatBridge.v','DecodeBridge.v','NormalizeBridge.v','ObservationFacts.v','ClassifyBridge.v','FmaNanBridge.v','FmaFiniteBridge.v','FmaInfiniteBridge.v','FmaBridge.v','CompareBridge.v','ClampBridge.v','ObservationBridge.v','FmaSwapBridge.v','PipelineBridge.v','PrefetchSchedule.v','KernelRecipe.v','StrideOverlapAnalysis.v','StridedOutput.v','PackedModel.v','NoNanTrace.v','MixedLoadBridge.v','VectorModel.v','KernelMemory.v','KernelArithmetic.v','KernelStep.v','KernelInput.v','KernelMachine.v','KernelLayout.v','KernelVectors.v','KernelNeon.v','KernelInit.v','KernelUpdate.v','KernelControl.v','KernelNeonFloat.v','KernelNeonInteger.v','KernelTailBits.v','KernelNeonStep.v','KernelNeonUnroll.v','KernelNeonObserve.v','KernelNeonTailObserve.v']:
            report=(rd/(f+'.log')).read_text()
            assert 'Axioms:' in report or 'Closed under the global context' in report,f
            axs=set(re.findall(r"^([A-Za-z_][A-Za-z_0-9.']*)\s*:",report,re.M))-{'Axioms'}
            aliases={x.split('.')[-1]:x for x in allowed if x.startswith('CNotation.')}
            axs={aliases.get(x,x) for x in axs}
            assert axs<=allowed,(f,sorted(axs-allowed))
            assert 'addr_of_arrow_field_inv' not in report
            status.setdefault('bridge_assumptions',{})[f]=sorted(axs)
        status['passed']=True;print('PASS fresh unified/reused models and concrete clamp examples (not kernel proof)')
    finally:(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
if __name__=='__main__':main()
