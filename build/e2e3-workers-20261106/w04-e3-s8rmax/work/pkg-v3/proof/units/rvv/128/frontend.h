/*@ Import Coq Require Import RmaxSpec.RmaxSpec */
/*@ Import Coq Require Import RmaxRvv.Lanes */
/*@ Import Coq Require Import RmaxRvv128.Model */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::missing_i: Z -> Z -> Z -> Z -> list Z -> Assertion)
               (CharArray::seg: Z -> Z -> Z -> list Z -> Assertion)
               (CharArray::undef_full: Z -> Z -> Assertion)
               (CharArray::undef_seg: Z -> Z -> Z -> Assertion)
               (CharArray::undef_missing_i: Z -> Z -> Z -> Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (replace_Znth: {A} -> Z -> A -> list A -> list A)
               (repeat_Z: {A} -> A -> Z -> list A)
               (rmax_values : Z -> Z -> list Z -> Z)
               (rmax_fold : Z -> list Z -> Z)
               (vmax_tu_list : Z -> list Z -> list Z -> list Z)
               (mx_inv : list Z -> Z -> list Z -> Prop)
               (vsetvl_rel : Z -> Z -> Z -> Prop)
               (vl_room : Z -> Z -> Z -> Prop) */
/*@ include strategies "rmax_char.strategies" */
/*@ include strategies "mod1.strategies" */
typedef unsigned long long size_t;
typedef signed char int8_t;
typedef struct vint8m8_t { signed char s[128]; } vint8m8_t;
typedef struct vint8m1_t { signed char s[16]; } vint8m1_t;
#define NULL 0
#define assert(c) qcp_assert(c)
