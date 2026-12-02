#ifndef VEKTO_CONTRACTS_HVX_H
#define VEKTO_CONTRACTS_HVX_H
/* Vekto contract library, Hexagon HVX (128-byte mode, __HVX_ARCH__ 66, __HVX_LENGTH__ 128) subset used by
   x8-lut-hvx-vlut32-u128, pointer (out-parameter) form. A vector is 128 byte lanes (array field of the struct),
   a vector pair 256 lanes (low vector first). Every contract states the written lanes as a named Coq function
   (contracts/HvxModel.v) of the read lanes. Faithfulness evidence: contracts/difftest/hvx_*.c (QEMU hexagon v67). */
/*@ Import Coq Require Import LutSpec.LutSpec */
/*@ Import Coq Require Import HvxL.HvxModel */
/*@ Import Coq Require Import HvxL.HvxStructModel */
/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (UCharArray::missing_i: Z -> Z -> Z -> Z -> list Z -> Assertion)
               (UCharArray::seg: Z -> Z -> Z -> list Z -> Assertion)
               (UCharArray::undef_full: Z -> Z -> Assertion)
               (UCharArray::undef_seg: Z -> Z -> Z -> Assertion)
               (UCharArray::undef_missing_i: Z -> Z -> Z -> Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (replace_Znth: {A} -> Z -> A -> list A -> list A)
               (repeat_Z: {A} -> A -> Z -> list A)
               (lut_list : list Z -> list Z -> list Z)
               (hvx_vloadu : list Z -> Z -> list Z)
               (hvx_vror : list Z -> Z -> list Z)
               (hvx_vshuffW : list Z -> list Z -> Z -> list Z)
               (hvx_loW : list Z -> list Z)
               (hvx_vlut32 : list Z -> list Z -> Z -> list Z)
               (hvx_vlut32or : list Z -> list Z -> list Z -> Z -> list Z)
               (hvx_lut_vtable : list Z -> list Z)
               (hvx_lut_vy : list Z -> list Z -> list Z -> list Z) */
/*@ include strategies "hvx.strategies" */
/*@ include strategies "mod1.strategies" */
typedef unsigned long long size_t;
typedef unsigned char uint8_t;
typedef struct HVX_Vector { unsigned char s[128]; } HVX_Vector;
typedef struct HVX_VectorPair { unsigned char s[256]; } HVX_VectorPair;
#define NULL 0
#define restrict
#define XNN_UNLIKELY(x) (x)
#define __attribute__(x)
#define assert(c) qcp_assert(c)
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;

void qcp_p_copy_HVX_Vector(HVX_Vector *qcp_r, const HVX_Vector *qcp_a)
/*@ With (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a->s, 128, V)
    Ensure UCharArray::full(qcp_a@pre->s, 128, V) * UCharArray::full(qcp_r@pre->s, 128, V) */;

void qcp_p_load_HVX_UVector_uint8_t(HVX_Vector *qcp_r, const uint8_t *qcp_a0)
/*@ With (n : Z) (L : list Z)
    Require 128 <= n && UCharArray::full(qcp_a0, n, L) * UCharArray::undef_full(qcp_r->s, 128)
    Ensure UCharArray::full(qcp_a0@pre, n, L) * UCharArray::full(qcp_r@pre->s, 128, hvx_vloadu(L, 0)) */;

void qcp_p_store_HVX_UVector_uint8_t(uint8_t *qcp_a0, const HVX_Vector *qcp_a1)
/*@ With (m : Z) (V : list Z)
    Require 128 <= m && UCharArray::undef_full(qcp_a0, m) * UCharArray::full(qcp_a1->s, 128, V)
    Ensure UCharArray::full(qcp_a0@pre, 128, V) * UCharArray::undef_full(qcp_a0@pre + 128, m - 128) *
           UCharArray::full(qcp_a1@pre->s, 128, V) */;

void qcp_p_store_HVX_Vector_uint8_t(uint8_t *qcp_a0, const HVX_Vector *qcp_a1)
/*@ With (V : list Z)
    Require UCharArray::undef_full(qcp_a0, 128) * UCharArray::full(qcp_a1->s, 128, V)
    Ensure UCharArray::full(qcp_a0@pre, 128, V) * UCharArray::full(qcp_a1@pre->s, 128, V) */;

void qcp_p_Q6_V_vror_VR(HVX_Vector *qcp_r, const HVX_Vector *qcp_a0, int qcp_a1)
/*@ With (U : list Z)
    Require UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, U)
    Ensure UCharArray::full(qcp_a0@pre->s, 128, U) * UCharArray::full(qcp_r@pre->s, 128, hvx_vror(U, qcp_a1@pre)) */;

void qcp_p_Q6_W_vshuff_VVR(HVX_VectorPair *qcp_r, const HVX_Vector *qcp_a0, const HVX_Vector *qcp_a1, int qcp_a2)
/*@ With (U : list Z) (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 256) * UCharArray::full(qcp_a0->s, 128, U) * UCharArray::full(qcp_a1->s, 128, V)
    Ensure UCharArray::full(qcp_a0@pre->s, 128, U) * UCharArray::full(qcp_a1@pre->s, 128, V) *
           UCharArray::full(qcp_r@pre->s, 256, hvx_vshuffW(U, V, qcp_a2@pre)) */;

void qcp_p_Q6_V_lo_W(HVX_Vector *qcp_r, const HVX_VectorPair *qcp_a0)
/*@ With (W : list Z)
    Require UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 256, W)
    Ensure UCharArray::full(qcp_a0@pre->s, 256, W) * UCharArray::full(qcp_r@pre->s, 128, hvx_loW(W)) */;

void qcp_p_Q6_Vb_vlut32_VbVbR(HVX_Vector *qcp_r, const HVX_Vector *qcp_a0, const HVX_Vector *qcp_a1, int qcp_a2)
/*@ With (U : list Z) (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, U) * UCharArray::full(qcp_a1->s, 128, V)
    Ensure UCharArray::full(qcp_a0@pre->s, 128, U) * UCharArray::full(qcp_a1@pre->s, 128, V) *
           UCharArray::full(qcp_r@pre->s, 128, hvx_vlut32(U, V, qcp_a2@pre)) */;

void qcp_p_Q6_Vb_vlut32or_VbVbVbR(HVX_Vector *qcp_r, const HVX_Vector *qcp_a0, const HVX_Vector *qcp_a1, const HVX_Vector *qcp_a2, int qcp_a3)
/*@ With (X : list Z) (U : list Z) (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, X) * UCharArray::full(qcp_a1->s, 128, U) *
            UCharArray::full(qcp_a2->s, 128, V)
    Ensure UCharArray::full(qcp_a0@pre->s, 128, X) * UCharArray::full(qcp_a1@pre->s, 128, U) * UCharArray::full(qcp_a2@pre->s, 128, V) *
           UCharArray::full(qcp_r@pre->s, 128, hvx_vlut32or(X, U, V, qcp_a3@pre)) */;
#endif
