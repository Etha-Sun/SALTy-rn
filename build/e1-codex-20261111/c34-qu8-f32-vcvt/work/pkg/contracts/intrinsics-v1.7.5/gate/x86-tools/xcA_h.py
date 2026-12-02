import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import xcA_mk, xcA_proofs
# writes scratch/xcA/H_<name>.v = header(W06) + BASE helpers, each "Lemma" prefixed with Time
f, hdr, stmt, proof = xcA_mk.gen('xc_W06_mm_sub_epi8')
b = xcA_proofs.BASE
b = re.sub(r'\n(Lemma|Ltac)', r'\nTime \1', b)
b = b.replace('Time Ltac', 'Ltac')
open(os.path.join(xcA_mk.XD, 'H_base.v'), 'w').write(hdr + b)
