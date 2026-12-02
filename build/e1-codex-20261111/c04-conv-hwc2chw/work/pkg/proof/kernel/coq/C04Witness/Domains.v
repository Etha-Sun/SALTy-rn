(* Complete public domains for the dynamically selected numerical layout. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Import Model.
From C04Witness Require Import Certificates.
Import ListNotations Snaive_C_Rules64. Local Open Scope Z_scope.
Lemma read_input_prefix : forall t a b,0<=t->window(read_map t a b)(t+4084)81.
Proof.
 intros t a b Ht;split;[lia|];split;[lia|];intros i Hi;apply address_present.
 unfold read_map,data_map;apply member_app_l,member_app_l;apply block_member;exact Hi.
Qed.
Lemma read_input_window : forall t a b,0<=t->window(read_map t a b)(t+4096)78.
Proof.
 intros t a b Ht;split;[lia|];split;[lia|];intros i Hi;apply address_present.
 unfold read_map,data_map;apply member_app_l,member_app_l.
 replace(t+4096+4*i)with(t+4084+4*(i+3))by ring;apply block_member;lia.
Qed.
Lemma read_zero_prefix : forall t a b,0<=t->window(read_map t a b)(t+12276)21.
Proof.
 intros t a b Ht;split;[lia|];split;[lia|];intros i Hi;apply address_present.
 unfold read_map,data_map;apply member_app_l,member_app_r,member_app_l;apply block_member;exact Hi.
Qed.
Lemma read_zero_window : forall t a b,0<=t->window(read_map t a b)(t+12288)18.
Proof.
 intros t a b Ht;split;[lia|];split;[lia|];intros i Hi;apply address_present.
 unfold read_map,data_map;apply member_app_l,member_app_r,member_app_l.
 replace(t+12288+4*i)with(t+12276+4*(i+3))by ring;apply block_member;lia.
Qed.
Lemma read_weights_window : forall t a b,0<=t->window(read_map t a b)(t+8192)112.
Proof.
 intros t a b Ht;split;[lia|];split;[lia|];intros i Hi;apply address_present.
 unfold read_map,data_map;apply member_app_l,member_app_r,member_app_r;apply block_member;exact Hi.
Qed.
Lemma read_params_window : forall t a b,window(read_map t a b)4 2.
Proof.
 intros t a b;split;[lia|];split;[lia|];intros i Hi;apply address_present.
 unfold read_map;apply member_app_r;destruct(params_map_cells a b)as[_[_[H4 H8]]].
 assert(i=0\/i=1)by lia;destruct H as[->| ->];[exact H4|exact H8].
Qed.
Theorem read_input_domain : forall t a b,t=0\/t=65536\/t=131072->
 input_domain(read_map t a b)(t+4096)(t+12288)(t+8192)4 5 5 1 0 3 4.
Proof.
 intros t a b Ht;assert(Hnon:0<=t)by lia.
 pose proof(read_input_window t a b Hnon);pose proof(read_zero_window t a b Hnon).
 pose proof(read_weights_window t a b Hnon);pose proof(read_params_window t a b).
 unfold input_domain;repeat first[assumption|apply conj].
 all:unfold footprint;destruct Ht as[ -> | [ -> | -> ]];vm_compute;intuition congruence.
Qed.
Theorem read_prefix_domain : forall t a b,t=0\/t=65536\/t=131072->
 b_prefix_domain(read_map t a b)(t+4096)(t+12288)5 5.
Proof.
 intros t a b Ht;assert(Hnon:0<=t)by lia.
 replace(t+4096-12)with(t+4084)by ring;replace(t+12288-12)with(t+12276)by ring.
 pose proof(read_input_prefix t a b Hnon);pose proof(read_zero_prefix t a b Hnon).
 unfold b_prefix_domain;replace(t+4096-12)with(t+4084)by ring;replace(t+12288-12)with(t+12276)by ring.
 repeat first[assumption|apply conj].
 all:unfold footprint;destruct Ht as[ -> | [ -> | -> ]];vm_compute;intuition congruence.
Qed.
Theorem read_output_owned : forall t,t=0\/t=65536\/t=131072->
 output_owned(owned t)(t+20480)12 36 4 0 3 3.
Proof.
 intros t Ht;split.
 - pose proof(data_nodup t Ht)as H;rewrite map_app in H;destruct(nd_app_parts _ _ H)as[_[Ho _]];exact Ho.
 - intros c y x HC HY HX;unfold owned.
   change(address_member(t+20480+c*36+y*12+4*x)(out_map t)).
   replace(t+20480+c*36+y*12+4*x)with(t+20480+4*(9*c+3*y+x))by ring.
   apply block_member;lia.
Qed.
Theorem read_output_layout : forall t,t=0\/t=65536\/t=131072->
 output_layout(t+20480)12 36 5 5 4 3.
Proof. intros t[ -> | [ -> | -> ]];unfold output_layout;vm_compute;intuition congruence. Qed.
Print Assumptions read_input_domain.
Print Assumptions read_prefix_domain.
Print Assumptions read_output_owned.
Print Assumptions read_output_layout.
