"""Byte-exact load tests and mixed-prefix checks on fully initialized concrete buffers."""
import random
from pathlib import Path

def cases():
 rng=random.Random(176);rows=[]
 for idx in range(17):
  for r in range(9):
   for pat in range(12):
    buf=[(j*37+pat*19)&255 for j in range(24)] if pat<8 else [rng.randrange(256) for _ in range(24)]
    for padding in range(4):
     m=buf[:]
     for j in range(idx+r,24):m[j]=[0,255,170,rng.randrange(256)][padding]
     rows.append(dict(idx=idx,r=r,mem=m))
 # Every byte pattern appears in every loaded lane, with offsets across the readable buffer.
 for b in range(256):rows.append(dict(idx=b%17,r=8,mem=[b]*24))
 return rows

def encode(c):return ' '.join(map(str,[c['idx'],c['r']]+c['mem']))
def zl(xs):return '['+';'.join(map(str,xs))+']'
def coq_file(cs,outs):
 return '''From Coq Require Import ZArith List Bool.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonMixedU8.
Import ListNotations. Local Open Scope Z_scope.
Definition cases : list (Z * Z * list Z * list Z) := [
'''+ ';\n'.join(f'({c["idx"]},{c["r"]},{zl(c["mem"])},{zl(o)})' for c,o in zip(cs,outs))+'''].
Definition expected_window (i : Z) (m : list Z) := n_vld1_u8 (win_get i 8 m).
Definition mixed_window (i r : Z) (m : list Z) := u8_some_pre (sublist 0 (i+r) m) (Zlength m-i-r).
Definition chk (c : Z * Z * list Z * list Z) :=
 let '(i,r,m,out) := c in leqb (expected_window i m) out && relb_ld1_u8_mix i (mixed_window i r m) out.
Lemma ok : forallb chk cases = true.
Proof. vm_compute. reflexivity. Qed.
'''
