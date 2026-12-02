"""xcC_specs.py: SPECS[lemma] = (blocks, proof) for tools/xcC_mk.py.  '@CBV@' is replaced by the cbv delta list of the generated proof."""
import os, re
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FO = ['fo_block.v', 'fo_block2.v']


def cbv_list(lem):
    gen = open(os.path.join(HERE, 'scratch', 'xc3', 'XCL_%s.v' % lem)).read()
    m = re.search(r'cbv beta delta \[([^\]]*)\]', gen)
    return m.group(1)


def proof(lem, lane_tac, pre=''):
    return ('Proof. intros; xdestr; cbv beta delta [%s]; xcomp; %s\n'
            '  repeat (apply cons_eq_intro; [ %s | ]); reflexivity.\nQed.\n') % (cbv_list(lem), pre, lane_tac)


SPECS = {}
SPECS['xc_W09_mm256_max_ps'] = (['mm_block.v'], proof('xc_W09_mm256_max_ps', 'apply mm_sel_gt; assumption'))
SPECS['xc_W07_mm256_max_ps'] = (['mm_block.v'], proof('xc_W07_mm256_max_ps', 'apply mm_w07_max; assumption'))
SPECS['xc_W07_mm256_min_ps'] = (['mm_block.v'], proof('xc_W07_mm256_min_ps', 'apply mm_w07_min; assumption'))
for l in ['xc_W21_mm256_max_ps', 'xc_W21_mm_max_ps', 'xc_W21_mm_max_ss']:
    SPECS[l] = (FO + ['w21_block.v'], proof(l, 'first [ (apply w21_lane; assumption) | reflexivity ]'))
for l in ['xc_W24_mm256_sqrt_ps', 'xc_W27_mm256_sqrt_ps']:
    SPECS[l] = (FO + ['sq_block.v'], proof(l, 'apply sq_lane; assumption', 'xsimpl;'))
W02P = '''Proof. intros; xdestr; cbv beta delta [%s]; xcomp; xsimpl;
  unfold X86Lib.X86Lib.R_mm256_mul_ps; split;
  [ reflexivity
  | intros j Hj;
    assert (Hj' : j = 0 \\/ j = 1 \\/ j = 2 \\/ j = 3 \\/ j = 4 \\/ j = 5 \\/ j = 6 \\/ j = 7) by lia;
    destruct Hj' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    cbv [Znth]; simpl; unfold X86Lib.X86Base.ok_mul_ps; left; apply w02_lane; assumption ].
Qed.
'''
SPECS['xc_W02_mm256_mul_ps'] = (FO + ['w02_block.v'], W02P % cbv_list('xc_W02_mm256_mul_ps'))
try:
    from xcC_specs2 import SPECS2
    SPECS.update(SPECS2)
except ImportError:
    pass
