/* Base declarations for the RmaxNeon units: types, Coq imports, CharArray predicates and strategies.
 * (Included by the intrinsics unit, the kernel unit and by the strategy file.)
 * int8x16_t is a struct of 16 scalar lanes; int8x8_t is a 64-bit register (lane k = byte k, little endian). */
#ifndef RMAXNEON_MODEL_H
#define RMAXNEON_MODEL_H
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef unsigned long long size_t;
typedef struct int8x16_t { int8_t s0; int8_t s1; int8_t s2; int8_t s3; int8_t s4; int8_t s5; int8_t s6; int8_t s7; int8_t s8; int8_t s9; int8_t s10; int8_t s11; int8_t s12; int8_t s13; int8_t s14; int8_t s15; } int8x16_t;
typedef unsigned long long int8x8_t;
/*@ Import Coq Require Import RmaxSpec.RmaxSpec */
/*@ Import Coq Require Import RmaxNeon.Model */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (CharArray::seg : Z -> Z -> Z -> list Z -> Assertion)
               (Znth : {A} -> Z -> list A -> A -> A)
               (rmax_values : Z -> Z -> list Z -> Z)
               (zmax : Z -> Z -> Z)
               (lane_inv : Z -> list Z -> Z -> Z -> Z -> list Z -> Prop)
               (int8_list : list Z -> Z -> Prop)
               (lane8 : Z -> Z -> Z)
               (pack8 : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z)
               (UndefStructPredint8x16_t : Z -> Assertion) */
/*@ include strategies "byte_arrays.strategies" */
#endif
