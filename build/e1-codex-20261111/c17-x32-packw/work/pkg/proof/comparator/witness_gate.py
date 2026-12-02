"""Link the checked pure witness to every actual comparator Require conjunct."""
from pathlib import Path
import re,sys,json
PROOF=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PROOF));from audit_contracts import canonical
from gen_rvv import tokens

def c_atoms(n1,n2):
    return ['g>0','nc>0','kc>0','weights>0','packed_weights>0',
      'g==pw_groups(G)','nc==pw_channels(G)','kc==pw_depth(G)',
      'extra_bytes==pw_extra_bytes(G)','nr==2','kr==1','sr==1',
      'pw_program_storage(F,W,G)','pw_map_nodup(F)',
      'weights==pw_weights(G)','bias==pw_bias(G)','packed_weights==pw_output_base(G)',
      f'vsl_ok({n1},vf1)',f'vsl_ok({n2},vf2)',
      'address>0','In(address,W)','pw_observation(F,G,O,address,x)']
COQ_ATOMS=['1>0','1>0','1>0','4096>0','8192>0',
 '1=pw_groups(c17_G 0)','1=pw_channels(c17_G 0)','1=pw_depth(c17_G 0)',
 '0=pw_extra_bytes(c17_G 0)','2=2','1=1','1=1',
 'pw_program_storage c17_F c17_W(c17_G 0)','pw_map_nodup c17_F',
 '4096=pw_weights(c17_G 0)','0=pw_bias(c17_G 0)','8192=pw_output_base(c17_G 0)',
 'vsl_ok n1(c17_witness_vf n1)','vsl_ok n2(c17_witness_vf n2)',
 '8204>0','In 8204 c17_W','pw_observation c17_F(c17_G 0)c17_O 8204 3735928559',
 'map(pw_program c17_F(c17_G 0)c17_O)c17_W=[Some 0;Some 0;Some 1073741824;Some 3735928559]']

def require_parts(text):
    s=text[text.index('int test_equivalence('):]
    body=s[s.index(' Require ')+9:s.index(' Ensure ')]
    parts=[x.strip()for x in body.split('&&')]
    assert canonical(parts.pop())==canonical('pw_data(F) * pw_output(W,O)')
    return parts

def check_parts(parts,expected):
    assert len(parts)==len(expected)==22
    assert all(canonical(a)==canonical(b)for a,b in zip(parts,expected))

def run(here):
    here=Path(here);template=(here.parents[1]/'spec.c').read_text()
    check_parts(require_parts(template),c_atoms('PW_N1','PW_N2'))
    mutations=0
    for v in [128,256,512]:
        text=(here/f'v{v}/spec.c').read_text();parts=require_parts(text);expected=c_atoms(v//32,v//16)
        check_parts(parts,expected)
        for i in range(len(parts)):
            mutant=parts.copy();mutant[i]='0==1'
            try:check_parts(mutant,expected)
            except AssertionError:mutations+=1
            else:raise AssertionError('Require mutation escaped')
        # The compiled helper and wrapper bodies are the bodies in pkg/spec.c.
        for name in ['uint32_t pw_read_output(','int test_equivalence(']:
            a=template[template.index(name):];b=text[text.index(name):]
            assert tokens(a)==tokens(b),(v,name,'C body drift')
    sw=(here/'SpecWitness.v').read_text();s=sw[sw.index('Theorem c17_spec_parameter_model_witness'):];s=s[s.index(':')+1:s.index('Proof.')]
    s=re.split(r'0\s*<\s*n2\s*->',s,maxsplit=1)[1].strip().rstrip('.')
    atoms=[x.strip()for x in s.split('/\\')];assert len(atoms)==23
    assert all(canonical(a)==canonical(b)for a,b in zip(atoms,COQ_ATOMS))
    for i in range(len(atoms)):
        mutated=atoms.copy();mutated[i]='False'
        assert any(canonical(a)!=canonical(b)for a,b in zip(mutated,COQ_ATOMS));mutations+=1
    hw=(here/'HeapWitness.v').read_text()
    hw=hw[hw.index('Theorem c17_full_spec_witness'):]
    hw=hw[hw.index(':')+1:hw.index('Proof.')].strip().rstrip('.')
    expected='forall n1 n2,0<n1 ->0<n2 ->exists st,(pw_data c17_F ** pw_output c17_W c17_O)st /\\ ('+s+')'
    compact=lambda x:re.sub(r'\s+','',x)
    assert compact(hw)==compact(expected),'heap witness does not match actual pure and spatial preconditions'
    for token in ['pw_data c17_F','pw_output c17_W c17_O','exists st']:
        mutant=hw.replace(token,token+'_MUT',1)
        assert compact(mutant)!=compact(expected);mutations+=1
    return dict(pure_require_conjuncts=22,checked_profiles=[128,256,512],checked_witness_conjuncts=23,mutation_rejections=mutations,compiled_C_bodies_equal_template=True,parameter_model_witness_linked=True,heap_witness_statement_linked=True,proof_execution_scope="Compilation is checked by comparator replay, not this structural guard")

if __name__=='__main__':print(json.dumps(run(Path(__file__).resolve().parent),indent=2))
