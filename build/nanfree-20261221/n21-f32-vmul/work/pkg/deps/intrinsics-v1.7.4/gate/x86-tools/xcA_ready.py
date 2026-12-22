#!/usr/bin/env python3
"""xcA_ready.py <lemma> <tactic-file> : evidence for the NEED_LP variant (extra hypothesis 0 <= a1 < 256) of a W07 srli lemma; writes scratch/xcA/ready_<lemma>.v and compiles it."""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import xcA_mk
lem = sys.argv[1]
tac = open(sys.argv[2]).read()
HELP = r'''
Lemma div_le_self : forall x s, 0 <= x -> 0 <= s -> x / 2 ^ s <= x.
Proof.
  intros x s Hx Hs. assert (H1 : 1 <= 2 ^ s) by (rewrite <- (Z.pow_0_r 2); apply Z.pow_le_mono_r; lia).
  apply Z.div_le_upper_bound; [lia|]. nia.
Qed.
Lemma div_nonneg_pow : forall x s, 0 <= x -> 0 <= s -> 0 <= x / 2 ^ s.
Proof. intros x s Hx Hs. apply Z.div_pos; [assumption|apply Z.pow_pos_nonneg; lia]. Qed.
Lemma ws32 : forall a, 0 <= a < 4294967296 -> ((a + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = a.
Proof. intros. zlia. Qed.
Lemma ws32b : forall a s, 0 <= a < 4294967296 -> 0 <= s -> ((a / 2 ^ s + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = a / 2 ^ s.
Proof.
  intros a s Ha Hs. pose proof (div_le_self a s ltac:(lia) Hs). pose proof (div_nonneg_pow a s ltac:(lia) Hs).
  set (q := a / 2 ^ s) in *. zlia.
Qed.
'''
HELP += r'''
Lemma ws32c : forall x, ((x mod 4294967296 + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = x mod 4294967296.
Proof. intros. zlia. Qed.
Lemma ws32d : forall a b s, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= s ->
  ((((a + 4294967296 * b) / 2 ^ s) / 4294967296 + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = ((a + 4294967296 * b) / 2 ^ s) / 4294967296.
Proof.
  intros a b s Ha Hb Hs. pose proof (div_le_self (a + 4294967296 * b) s ltac:(lia) Hs). pose proof (div_nonneg_pow (a + 4294967296 * b) s ltac:(lia) Hs).
  set (q := (a + 4294967296 * b) / 2 ^ s) in *.
  assert (q / 4294967296 < 4294967296) by (apply Z.div_lt_upper_bound; lia).
  assert (0 <= q / 4294967296) by (apply Z.div_pos; lia).
  set (u := q / 4294967296) in *. zlia.
Qed.
'''
f, hdr, stmt, proof = xcA_mk.gen(lem)
assert 'lanes_ok X0 -> ' in stmt
stmt2 = stmt.replace('lanes_ok X0 -> ', 'lanes_ok X0 -> 0 <= a1 < 256 -> ', 1)
d = xcA_mk.delta(proof)
body = HELP + stmt2 + '\nProof.\nintros; xdestr; cbv beta delta [%s].\n' % d + tac + '\nQed.\n'
path = os.path.join(xcA_mk.XD, 'ready_%s.v' % lem)
open(path, 'w').write(hdr + body)
r = subprocess.run(['python3', os.path.join(xcA_mk.HERE, 'tools', 'xcA_one.py'), path, f['pk'], '5000'], capture_output=True, text=True)
print(r.stdout[:5000])
