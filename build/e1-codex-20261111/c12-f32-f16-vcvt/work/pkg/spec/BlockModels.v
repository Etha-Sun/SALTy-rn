From Coq Require Import ZArith List.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Open Scope Z_scope.
(* Compositions of published intrinsic functions for A's four-lane block and
   Bopt's active RVV block. They do not define or alter intrinsic semantics. *)
Definition a_block4 (X : list Z) : list Z :=
 let A := n_vabsq_f32 X in
 let bias := n_vmaxq_u32
   (n_vandq_u32 (n_vaddq_u32 A (n_vdupq_n_u32 125829120))
     (n_vdupq_n_u32 2139095040)) (n_vdupq_n_u32 1073741824) in
 let f := n_vaddq_f32
   (n_vmulq_f32 (n_vmulq_f32 A (repeat 2004877312 4)) (repeat 142606336 4)) bias in
 let ex := n_vand_u16 (n_vshrn_n_u32 f 13) (repeat 31744 4) in
 let mt := n_vand_u16 (n_vmovn_u32 f) (repeat 4095 4) in
 let sg := n_vand_u16 (n_vshrn_n_u32 X 16) (repeat 32768 4) in
 let nm := n_vmovn_u32 (n_vcgtq_u32 A (n_vdupq_n_u32 2139095040)) in
 n_vorr_u16 (n_vbsl_u16 nm (repeat 32256 4) (n_vadd_u16 mt ex)) sg.
Definition b_block (vl : Z) (X : list Z) : list Z :=
 let A := rv_vfabs_list vl X in
 let bias := rv_vmax_u32_list vl
   (rv_vand_vx_u32_list vl (rv_vadd_vx_i32_list vl A 125829120) 2139095040) 1073741824 in
 let f := rv_vfmadd_vf_list vl (rv_vfmul_vf_list vl A 2004877312) bias 142606336 in
 let ex := rv_vand_vx_u16_list vl (rv_vnsrl_32_16_list vl f 13) 31744 in
 let mt := rv_vand_vx_u16_list vl (rv_vnsrl_32_16_list vl f 0) 4095 in
 let sg := rv_vand_vx_u16_list vl (rv_vnsrl_32_16_list vl X 16) 32768 in
 rv_vor_vv_u16_list vl (rv_vadd_vv_u16_list vl mt ex) sg.
Lemma qnan_A : a_block4 [2143289344;0;0;0] = [32256;0;0;0].
Proof. vm_compute. reflexivity. Qed.
Lemma qnan_B : b_block 1 [2143289344] = [31744].
Proof. vm_compute. reflexivity. Qed.
Lemma qnan_blocks_differ : hd 0 (a_block4 [2143289344;0;0;0]) <> hd 0 (b_block 1 [2143289344]).
Proof. rewrite qnan_A, qnan_B. discriminate. Qed.
Lemma negative_qnan_A : a_block4 [4290772992;0;0;0] = [65024;0;0;0].
Proof. vm_compute. reflexivity. Qed.
Lemma negative_qnan_B : b_block 1 [4290772992] = [64512].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions qnan_A.
Print Assumptions qnan_B.
Print Assumptions qnan_blocks_differ.
Print Assumptions negative_qnan_A.
Print Assumptions negative_qnan_B.
