From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv.
Import ListNotations.
Local Open Scope Z_scope.
Definition example_env : PoolEnv :=
 {|env_pixels:=1;env_rows:=1;env_channels:=1;
 env_input:=56;env_offset:=0;env_stride:=0;env_output:=64;env_index:=80;
 env_input_inc:=8;env_output_inc:=4;env_index_inc:=4;
 env_fbase:=40;env_pbase:=56;env_obase:=64;env_ibase:=80;
 env_F:=[Some (of32 0);None;None;None];env_P:=[40];
 env_O:=[None;None;None;None];env_I:=[None;None;None;None] |}.
Lemma example_env_valid : pool_valid example_env.
Proof.
 unfold pool_valid.
 split;[split;[change(Forall(fun x=>0<=x<18446744073709551616)[56;0;0;64;80;8;4;4]);repeat constructor;lia|change(0<1<18446744073709551616);lia]|].
 do 2 (split;[change(0<1<18446744073709551616);lia|]).
 split;[change(bounded_buffer 40 4 4);unfold bounded_buffer;lia|].
 split;[change(bounded_buffer 56 1 8);unfold bounded_buffer;lia|].
 split;[change(bounded_buffer 64 4 4);unfold bounded_buffer;lia|].
 split;[change(bounded_buffer 80 4 4);unfold bounded_buffer;lia|].
 intros pix HP. change(0<=pix<1)in HP. assert(pix=0)by lia;subst pix.
 cbn [example_env env_pixels env_rows env_channels env_F env_P env_O env_I].
 do 9 (split;[vm_compute;intuition congruence|]).
 intros row HR. change(0<=row<1)in HR. assert(row=0)by lia;subst row.
 do 3 (split;[vm_compute;intuition congruence|]).
 intros ch HC. change(0<=ch<1)in HC. assert(ch=0)by lia;subst ch.
 exists(of32 0);reflexivity.
Qed.
Lemma min_vsl_valid : forall N,0<N ->vsl_ok N (fun a=>Z.min a N).
Proof.
 intros N HN. unfold vsl_ok,vsetvl_rel;intros a Ha.
 destruct(Z_le_dec a N);[rewrite Z.min_l by lia|rewrite Z.min_r by lia];lia.
Qed.
