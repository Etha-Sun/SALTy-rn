import json, os, re
d = os.path.dirname(os.path.abspath(__file__))
b = json.load(open(os.path.join(d, 'BUILD.json')))
if 'xc/pool.v' not in b['order']:
    b['order'].insert(1, 'xc/pool.v')
json.dump(b, open(os.path.join(d, 'BUILD.json'), 'w'), indent=1)
if os.path.exists(os.path.join(d, 'pool.v')):
    os.replace(os.path.join(d, 'pool.v'), os.path.join(d, 'xc', 'pool.v'))
s = open(os.path.join(d, 'XC_W14.v')).read()
a = s.index("Lemma xc_W14_vredmax_val")
s = s[:a] + '''Lemma xc_W14_rv_fmax_range : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= rv_fmax a b < 4294967296.
Proof.
  intros a b Ha Hb. unfold rv_fmax. destruct (isnan32 a); [destruct (isnan32 b); [vm_compute; split; discriminate|lia]|].
  destruct (isnan32 b); [lia|]. destruct (Binary.Bcompare 24 128 (of32 a) (of32 b)) as [[| |]|]; try lia.
  destruct (sign32 a); lia.
Qed.

Lemma xc_W14_vredmax_val : forall vl V init,
  (forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> WL.rvv_fmax a b = rv_fmax a b) ->
  0 <= init < 4294967296 -> Forall (fun z => 0 <= z < 4294967296) (sublist 0 vl V) ->
  WL.vredmax_val vl V init = rv_vfredmax_val vl V init.
Proof.
  intros vl V init H Hi Hl. unfold WL.vredmax_val, rv_vfredmax_val. remember (sublist 0 vl V) as l. clear Heql.
  revert init Hi Hl. induction l as [|x l IH]; intros init Hi Hl; simpl; [reflexivity|].
  inversion Hl; subst. rewrite H by assumption. apply IH; [apply xc_W14_rv_fmax_range; assumption | assumption].
Qed.
'''
open(os.path.join(d, 'XC_W14.v'), 'w').write(s)
