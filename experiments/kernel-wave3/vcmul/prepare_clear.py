"""Add only a hypothesis-clearing strategy to the frozen original proof candidate."""
from pathlib import Path
import difflib
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
out = HERE/'clear-v01'
out.mkdir(exist_ok=False)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
strategy = r'''
/*@ \wp::strategy VcmulEntrySMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy VcmulEntryFilter:
      \tactic("Wp.filter",\children(VcmulEntrySMT)),VcmulEntrySMT;
    \wp::strategy VcmulEntryClear:
      \tactic("Wp.clear",\when(Fact:(\forall integer J; P)),
        \select(Fact),\children(VcmulEntryClear)),VcmulEntryFilter;
    \wp::proof VcmulEntryClear: memory_a_entry_valid,memory_b_entry_valid,memory_o_entry_valid;
*/
'''
previous = (HERE/'.build/seed01/annotated/harness.c').read_text()
extra = ''.join(difflib.unified_diff(previous.splitlines(True), (previous+strategy).splitlines(True),
                                     fromfile='a/harness.c',tofile='b/harness.c'))
(out/'proof.patch').write_text((HERE/'proof.patch').read_text()+extra)
frozen = json.loads((HERE/'frozen.json').read_text())
frozen['proof_patches'] = [str((out/'proof.patch').relative_to(ROOT))]
frozen['clear_experiment'] = 'Delete quantified hypotheses in selected validity VCs; original public goals and ordinary C remain unchanged.'
(out/'frozen.json').write_text(json.dumps(frozen,indent=2)+'\n')
sys.path.insert(0,str(ROOT/'tools'))
import shim_c_campaign_private as campaign
_,guard = campaign.prepare(out,sha(out/'frozen.json'),'prepare01')
(out/'source-guard.json').write_text(json.dumps(guard,indent=2)+'\n')
source = Path(guard['annotated'])
baseline = HERE/'.build/seed01/annotated'
assert (source/'spec.h').read_bytes() == (baseline/'spec.h').read_bytes()
assert all((source/p.name).read_bytes()==p.read_bytes() for p in baseline.iterdir()
           if p.is_file() and p.suffix in {'.c','.h'} and p.name != 'harness.c')
print(json.dumps({'tokens':guard['tokens'],'guard_passed':guard['passed'],
                  'proof_sha256':sha(out/'proof.patch'),'source':str(source)}))
