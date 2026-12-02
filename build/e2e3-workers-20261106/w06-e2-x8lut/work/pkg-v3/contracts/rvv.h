/*@ Import Coq Require Import LutSpec.LutSpec */
/*@ Import Coq Require Import LutRvv@VLENB@.Model */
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
               (vsetvl_rel : Z -> Z -> Z -> Prop) */
/*@ include strategies "lut_u8.strategies" */
/*@ include strategies "mod1.strategies" */
typedef unsigned long long size_t;
typedef unsigned char uint8_t;
typedef struct vuint8m8_t { unsigned char s[@VLENB@]; } vuint8m8_t;
#define NULL 0
#define assert(c) qcp_assert(c)
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
size_t __riscv_vsetvl_e8m8(size_t avl)
/*@ Require 0 < avl && avl <= INT64_MAX && emp
    Ensure vsetvl_rel(@VLENB@, avl@pre, __return) && 1 <= __return && __return <= avl@pre && emp */;
void qcp_p_vle8_v_u8m8(vuint8m8_t *qcp_r, const uint8_t *qcp_a0, size_t qcp_a1)
/*@ With (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= n && qcp_a1 <= @VLENB@ &&
            UCharArray::full(qcp_a0, n, L) * UCharArray::undef_full(qcp_r->s, @VLENB@)
    Ensure exists T, Zlength(T) == @VLENB@ - qcp_a1@pre &&
           UCharArray::full(qcp_a0@pre, n, L) *
           UCharArray::full(qcp_r@pre->s, @VLENB@, app(sublist(0, qcp_a1@pre, L), T)) */;
void qcp_p_vluxei8_v_u8m8(vuint8m8_t *qcp_r, const uint8_t *qcp_a0, const vuint8m8_t *qcp_a1, size_t qcp_a2)
/*@ With (TB : list Z) (X : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= @VLENB@ &&
            UCharArray::full(qcp_a0, 256, TB) * UCharArray::full(qcp_a1->s, @VLENB@, X) * UCharArray::undef_full(qcp_r->s, @VLENB@)
    Ensure exists T, Zlength(T) == @VLENB@ - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre, 256, TB) * UCharArray::full(qcp_a1@pre->s, @VLENB@, X) *
           UCharArray::full(qcp_r@pre->s, @VLENB@, app(lut_list(TB, sublist(0, qcp_a2@pre, X)), T)) */;
void qcp_p_vse8_v_u8m8(uint8_t *qcp_a0, const vuint8m8_t *qcp_a1, size_t qcp_a2)
/*@ With (m : Z) (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= m && qcp_a2 <= @VLENB@ &&
            UCharArray::undef_full(qcp_a0, m) * UCharArray::full(qcp_a1->s, @VLENB@, V)
    Ensure UCharArray::full(qcp_a0@pre, qcp_a2@pre, sublist(0, qcp_a2@pre, V)) *
           UCharArray::undef_full(qcp_a0@pre + qcp_a2@pre, m - qcp_a2@pre) *
           UCharArray::full(qcp_a1@pre->s, @VLENB@, V) */;
