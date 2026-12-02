// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/x8-lut/avx2.c.in
//   Generator: tools/xngen
//
// Copyright 2021 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <immintrin.h>
    
#include "src/xnnpack/common.h"
#include "src/xnnpack/intrinsics-polyfill.h"
#include "src/xnnpack/lut.h"


void xnn_x8_lut_ukernel__avx2_u128(
    size_t batch,
    const uint8_t* input,
    uint8_t* output,
    const uint8_t* restrict table)
{
  assert(batch != 0);
  assert(batch % sizeof(uint8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  __m128i qcpv_h1;
  qcpo__mm_load_si128(&qcpv_h1, (const __m128i*) table);
  __m256i vt0;
  qcpo__mm256_broadcastsi128_si256(&vt0, &qcpv_h1);
  __m128i qcpv_h2;
  qcpo__mm_load_si128(&qcpv_h2, (const __m128i*) (table + 16));
  __m256i vt1;
  qcpo__mm256_broadcastsi128_si256(&vt1, &qcpv_h2);
  __m128i qcpv_h3;
  qcpo__mm_load_si128(&qcpv_h3, (const __m128i*) (table + 32));
  __m256i vt2;
  qcpo__mm256_broadcastsi128_si256(&vt2, &qcpv_h3);
  __m128i qcpv_h4;
  qcpo__mm_load_si128(&qcpv_h4, (const __m128i*) (table + 48));
  __m256i vt3;
  qcpo__mm256_broadcastsi128_si256(&vt3, &qcpv_h4);
  __m128i qcpv_h5;
  qcpo__mm_load_si128(&qcpv_h5, (const __m128i*) (table + 64));
  __m256i vt4;
  qcpo__mm256_broadcastsi128_si256(&vt4, &qcpv_h5);
  __m128i qcpv_h6;
  qcpo__mm_load_si128(&qcpv_h6, (const __m128i*) (table + 80));
  __m256i vt5;
  qcpo__mm256_broadcastsi128_si256(&vt5, &qcpv_h6);
  __m128i qcpv_h7;
  qcpo__mm_load_si128(&qcpv_h7, (const __m128i*) (table + 96));
  __m256i vt6;
  qcpo__mm256_broadcastsi128_si256(&vt6, &qcpv_h7);
  __m128i qcpv_h8;
  qcpo__mm_load_si128(&qcpv_h8, (const __m128i*) (table + 112));
  __m256i vt7;
  qcpo__mm256_broadcastsi128_si256(&vt7, &qcpv_h8);
  __m128i qcpv_h9;
  qcpo__mm_load_si128(&qcpv_h9, (const __m128i*) (table + 128));
  __m256i vt8;
  qcpo__mm256_broadcastsi128_si256(&vt8, &qcpv_h9);
  __m128i qcpv_h10;
  qcpo__mm_load_si128(&qcpv_h10, (const __m128i*) (table + 144));
  __m256i vt9;
  qcpo__mm256_broadcastsi128_si256(&vt9, &qcpv_h10);
  __m128i qcpv_h11;
  qcpo__mm_load_si128(&qcpv_h11, (const __m128i*) (table + 160));
  __m256i vtA;
  qcpo__mm256_broadcastsi128_si256(&vtA, &qcpv_h11);
  __m128i qcpv_h12;
  qcpo__mm_load_si128(&qcpv_h12, (const __m128i*) (table + 176));
  __m256i vtB;
  qcpo__mm256_broadcastsi128_si256(&vtB, &qcpv_h12);
  __m128i qcpv_h13;
  qcpo__mm_load_si128(&qcpv_h13, (const __m128i*) (table + 192));
  __m256i vtC;
  qcpo__mm256_broadcastsi128_si256(&vtC, &qcpv_h13);
  __m128i qcpv_h14;
  qcpo__mm_load_si128(&qcpv_h14, (const __m128i*) (table + 208));
  __m256i vtD;
  qcpo__mm256_broadcastsi128_si256(&vtD, &qcpv_h14);
  __m128i qcpv_h15;
  qcpo__mm_load_si128(&qcpv_h15, (const __m128i*) (table + 224));
  __m256i vtE;
  qcpo__mm256_broadcastsi128_si256(&vtE, &qcpv_h15);
  __m128i qcpv_h16;
  qcpo__mm_load_si128(&qcpv_h16, (const __m128i*) (table + 240));
  __m256i vtF;
  qcpo__mm256_broadcastsi128_si256(&vtF, &qcpv_h16);

  __m256i vtable0;
  qcp_copy___m256i(&vtable0, &vt0);
  __m256i vtable1;
  qcpo__mm256_xor_si256(&vtable1, &vt0, &vt1);
  __m256i vtable2;
  qcpo__mm256_xor_si256(&vtable2, &vt1, &vt2);
  __m256i vtable3;
  qcpo__mm256_xor_si256(&vtable3, &vt2, &vt3);
  __m256i vtable4;
  qcpo__mm256_xor_si256(&vtable4, &vt3, &vt4);
  __m256i vtable5;
  qcpo__mm256_xor_si256(&vtable5, &vt4, &vt5);
  __m256i vtable6;
  qcpo__mm256_xor_si256(&vtable6, &vt5, &vt6);
  __m256i vtable7;
  qcpo__mm256_xor_si256(&vtable7, &vt6, &vt7);
  __m256i qcpv_h17;
  qcpo__mm256_xor_si256(&qcpv_h17, &vt7, &vt8);
  __m256i vtable8;
  qcpo__mm256_xor_si256(&vtable8, &qcpv_h17, &vtable0);
  __m256i qcpv_h18;
  qcpo__mm256_xor_si256(&qcpv_h18, &vt8, &vt9);
  __m256i vtable9;
  qcpo__mm256_xor_si256(&vtable9, &qcpv_h18, &vtable1);
  __m256i qcpv_h19;
  qcpo__mm256_xor_si256(&qcpv_h19, &vt9, &vtA);
  __m256i vtableA;
  qcpo__mm256_xor_si256(&vtableA, &qcpv_h19, &vtable2);
  __m256i qcpv_h20;
  qcpo__mm256_xor_si256(&qcpv_h20, &vtA, &vtB);
  __m256i vtableB;
  qcpo__mm256_xor_si256(&vtableB, &qcpv_h20, &vtable3);
  __m256i qcpv_h21;
  qcpo__mm256_xor_si256(&qcpv_h21, &vtB, &vtC);
  __m256i vtableC;
  qcpo__mm256_xor_si256(&vtableC, &qcpv_h21, &vtable4);
  __m256i qcpv_h22;
  qcpo__mm256_xor_si256(&qcpv_h22, &vtC, &vtD);
  __m256i vtableD;
  qcpo__mm256_xor_si256(&vtableD, &qcpv_h22, &vtable5);
  __m256i qcpv_h23;
  qcpo__mm256_xor_si256(&qcpv_h23, &vtD, &vtE);
  __m256i vtableE;
  qcpo__mm256_xor_si256(&vtableE, &qcpv_h23, &vtable6);
  __m256i qcpv_h24;
  qcpo__mm256_xor_si256(&qcpv_h24, &vtE, &vtF);
  __m256i vtableF;
  qcpo__mm256_xor_si256(&vtableF, &qcpv_h24, &vtable7);

  __m256i voffset;
  qcpo__mm256_set1_epi8(&voffset, 16);
  for (; batch >= 128 * sizeof(uint8_t); batch -= 128 * sizeof(uint8_t)) {
    __m256i vx0;
    qcpo__mm256_loadu_si256(&vx0, (const __m256i*) input);
    __m256i vx1;
    qcpo__mm256_loadu_si256(&vx1, (const __m256i*) (input + 32));
    __m256i vx2;
    qcpo__mm256_loadu_si256(&vx2, (const __m256i*) (input + 64));
    __m256i vx3;
    qcpo__mm256_loadu_si256(&vx3, (const __m256i*) (input + 96));
    input += 128;

    __m256i vy0;
    qcpo__mm256_shuffle_epi8(&vy0, &vtable0, &vx0);
    __m256i vy1;
    qcpo__mm256_shuffle_epi8(&vy1, &vtable0, &vx1);
    __m256i vy2;
    qcpo__mm256_shuffle_epi8(&vy2, &vtable0, &vx2);
    __m256i vy3;
    qcpo__mm256_shuffle_epi8(&vy3, &vtable0, &vx3);

    {
      __m256i qcpv_t1;
      qcpo__mm256_sub_epi8(&qcpv_t1, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t1);
    }
    {
      __m256i qcpv_t2;
      qcpo__mm256_sub_epi8(&qcpv_t2, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t2);
    }
    {
      __m256i qcpv_t3;
      qcpo__mm256_sub_epi8(&qcpv_t3, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t3);
    }
    {
      __m256i qcpv_t4;
      qcpo__mm256_sub_epi8(&qcpv_t4, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t4);
    }
    __m256i qcpv_h25;
    qcpo__mm256_shuffle_epi8(&qcpv_h25, &vtable1, &vx0);
    {
      __m256i qcpv_t5;
      qcpo__mm256_xor_si256(&qcpv_t5, &vy0, &qcpv_h25);
      qcp_copy___m256i(&vy0, &qcpv_t5);
    }
    __m256i qcpv_h26;
    qcpo__mm256_shuffle_epi8(&qcpv_h26, &vtable1, &vx1);
    {
      __m256i qcpv_t6;
      qcpo__mm256_xor_si256(&qcpv_t6, &vy1, &qcpv_h26);
      qcp_copy___m256i(&vy1, &qcpv_t6);
    }
    __m256i qcpv_h27;
    qcpo__mm256_shuffle_epi8(&qcpv_h27, &vtable1, &vx2);
    {
      __m256i qcpv_t7;
      qcpo__mm256_xor_si256(&qcpv_t7, &vy2, &qcpv_h27);
      qcp_copy___m256i(&vy2, &qcpv_t7);
    }
    __m256i qcpv_h28;
    qcpo__mm256_shuffle_epi8(&qcpv_h28, &vtable1, &vx3);
    {
      __m256i qcpv_t8;
      qcpo__mm256_xor_si256(&qcpv_t8, &vy3, &qcpv_h28);
      qcp_copy___m256i(&vy3, &qcpv_t8);
    }
    {
      __m256i qcpv_t9;
      qcpo__mm256_sub_epi8(&qcpv_t9, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t9);
    }
    {
      __m256i qcpv_t10;
      qcpo__mm256_sub_epi8(&qcpv_t10, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t10);
    }
    {
      __m256i qcpv_t11;
      qcpo__mm256_sub_epi8(&qcpv_t11, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t11);
    }
    {
      __m256i qcpv_t12;
      qcpo__mm256_sub_epi8(&qcpv_t12, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t12);
    }
    __m256i qcpv_h29;
    qcpo__mm256_shuffle_epi8(&qcpv_h29, &vtable2, &vx0);
    {
      __m256i qcpv_t13;
      qcpo__mm256_xor_si256(&qcpv_t13, &vy0, &qcpv_h29);
      qcp_copy___m256i(&vy0, &qcpv_t13);
    }
    __m256i qcpv_h30;
    qcpo__mm256_shuffle_epi8(&qcpv_h30, &vtable2, &vx1);
    {
      __m256i qcpv_t14;
      qcpo__mm256_xor_si256(&qcpv_t14, &vy1, &qcpv_h30);
      qcp_copy___m256i(&vy1, &qcpv_t14);
    }
    __m256i qcpv_h31;
    qcpo__mm256_shuffle_epi8(&qcpv_h31, &vtable2, &vx2);
    {
      __m256i qcpv_t15;
      qcpo__mm256_xor_si256(&qcpv_t15, &vy2, &qcpv_h31);
      qcp_copy___m256i(&vy2, &qcpv_t15);
    }
    __m256i qcpv_h32;
    qcpo__mm256_shuffle_epi8(&qcpv_h32, &vtable2, &vx3);
    {
      __m256i qcpv_t16;
      qcpo__mm256_xor_si256(&qcpv_t16, &vy3, &qcpv_h32);
      qcp_copy___m256i(&vy3, &qcpv_t16);
    }
    {
      __m256i qcpv_t17;
      qcpo__mm256_sub_epi8(&qcpv_t17, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t17);
    }
    {
      __m256i qcpv_t18;
      qcpo__mm256_sub_epi8(&qcpv_t18, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t18);
    }
    {
      __m256i qcpv_t19;
      qcpo__mm256_sub_epi8(&qcpv_t19, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t19);
    }
    {
      __m256i qcpv_t20;
      qcpo__mm256_sub_epi8(&qcpv_t20, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t20);
    }
    __m256i qcpv_h33;
    qcpo__mm256_shuffle_epi8(&qcpv_h33, &vtable3, &vx0);
    {
      __m256i qcpv_t21;
      qcpo__mm256_xor_si256(&qcpv_t21, &vy0, &qcpv_h33);
      qcp_copy___m256i(&vy0, &qcpv_t21);
    }
    __m256i qcpv_h34;
    qcpo__mm256_shuffle_epi8(&qcpv_h34, &vtable3, &vx1);
    {
      __m256i qcpv_t22;
      qcpo__mm256_xor_si256(&qcpv_t22, &vy1, &qcpv_h34);
      qcp_copy___m256i(&vy1, &qcpv_t22);
    }
    __m256i qcpv_h35;
    qcpo__mm256_shuffle_epi8(&qcpv_h35, &vtable3, &vx2);
    {
      __m256i qcpv_t23;
      qcpo__mm256_xor_si256(&qcpv_t23, &vy2, &qcpv_h35);
      qcp_copy___m256i(&vy2, &qcpv_t23);
    }
    __m256i qcpv_h36;
    qcpo__mm256_shuffle_epi8(&qcpv_h36, &vtable3, &vx3);
    {
      __m256i qcpv_t24;
      qcpo__mm256_xor_si256(&qcpv_t24, &vy3, &qcpv_h36);
      qcp_copy___m256i(&vy3, &qcpv_t24);
    }
    {
      __m256i qcpv_t25;
      qcpo__mm256_sub_epi8(&qcpv_t25, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t25);
    }
    {
      __m256i qcpv_t26;
      qcpo__mm256_sub_epi8(&qcpv_t26, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t26);
    }
    {
      __m256i qcpv_t27;
      qcpo__mm256_sub_epi8(&qcpv_t27, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t27);
    }
    {
      __m256i qcpv_t28;
      qcpo__mm256_sub_epi8(&qcpv_t28, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t28);
    }
    __m256i qcpv_h37;
    qcpo__mm256_shuffle_epi8(&qcpv_h37, &vtable4, &vx0);
    {
      __m256i qcpv_t29;
      qcpo__mm256_xor_si256(&qcpv_t29, &vy0, &qcpv_h37);
      qcp_copy___m256i(&vy0, &qcpv_t29);
    }
    __m256i qcpv_h38;
    qcpo__mm256_shuffle_epi8(&qcpv_h38, &vtable4, &vx1);
    {
      __m256i qcpv_t30;
      qcpo__mm256_xor_si256(&qcpv_t30, &vy1, &qcpv_h38);
      qcp_copy___m256i(&vy1, &qcpv_t30);
    }
    __m256i qcpv_h39;
    qcpo__mm256_shuffle_epi8(&qcpv_h39, &vtable4, &vx2);
    {
      __m256i qcpv_t31;
      qcpo__mm256_xor_si256(&qcpv_t31, &vy2, &qcpv_h39);
      qcp_copy___m256i(&vy2, &qcpv_t31);
    }
    __m256i qcpv_h40;
    qcpo__mm256_shuffle_epi8(&qcpv_h40, &vtable4, &vx3);
    {
      __m256i qcpv_t32;
      qcpo__mm256_xor_si256(&qcpv_t32, &vy3, &qcpv_h40);
      qcp_copy___m256i(&vy3, &qcpv_t32);
    }
    {
      __m256i qcpv_t33;
      qcpo__mm256_sub_epi8(&qcpv_t33, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t33);
    }
    {
      __m256i qcpv_t34;
      qcpo__mm256_sub_epi8(&qcpv_t34, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t34);
    }
    {
      __m256i qcpv_t35;
      qcpo__mm256_sub_epi8(&qcpv_t35, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t35);
    }
    {
      __m256i qcpv_t36;
      qcpo__mm256_sub_epi8(&qcpv_t36, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t36);
    }
    __m256i qcpv_h41;
    qcpo__mm256_shuffle_epi8(&qcpv_h41, &vtable5, &vx0);
    {
      __m256i qcpv_t37;
      qcpo__mm256_xor_si256(&qcpv_t37, &vy0, &qcpv_h41);
      qcp_copy___m256i(&vy0, &qcpv_t37);
    }
    __m256i qcpv_h42;
    qcpo__mm256_shuffle_epi8(&qcpv_h42, &vtable5, &vx1);
    {
      __m256i qcpv_t38;
      qcpo__mm256_xor_si256(&qcpv_t38, &vy1, &qcpv_h42);
      qcp_copy___m256i(&vy1, &qcpv_t38);
    }
    __m256i qcpv_h43;
    qcpo__mm256_shuffle_epi8(&qcpv_h43, &vtable5, &vx2);
    {
      __m256i qcpv_t39;
      qcpo__mm256_xor_si256(&qcpv_t39, &vy2, &qcpv_h43);
      qcp_copy___m256i(&vy2, &qcpv_t39);
    }
    __m256i qcpv_h44;
    qcpo__mm256_shuffle_epi8(&qcpv_h44, &vtable5, &vx3);
    {
      __m256i qcpv_t40;
      qcpo__mm256_xor_si256(&qcpv_t40, &vy3, &qcpv_h44);
      qcp_copy___m256i(&vy3, &qcpv_t40);
    }
    {
      __m256i qcpv_t41;
      qcpo__mm256_sub_epi8(&qcpv_t41, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t41);
    }
    {
      __m256i qcpv_t42;
      qcpo__mm256_sub_epi8(&qcpv_t42, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t42);
    }
    {
      __m256i qcpv_t43;
      qcpo__mm256_sub_epi8(&qcpv_t43, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t43);
    }
    {
      __m256i qcpv_t44;
      qcpo__mm256_sub_epi8(&qcpv_t44, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t44);
    }
    __m256i qcpv_h45;
    qcpo__mm256_shuffle_epi8(&qcpv_h45, &vtable6, &vx0);
    {
      __m256i qcpv_t45;
      qcpo__mm256_xor_si256(&qcpv_t45, &vy0, &qcpv_h45);
      qcp_copy___m256i(&vy0, &qcpv_t45);
    }
    __m256i qcpv_h46;
    qcpo__mm256_shuffle_epi8(&qcpv_h46, &vtable6, &vx1);
    {
      __m256i qcpv_t46;
      qcpo__mm256_xor_si256(&qcpv_t46, &vy1, &qcpv_h46);
      qcp_copy___m256i(&vy1, &qcpv_t46);
    }
    __m256i qcpv_h47;
    qcpo__mm256_shuffle_epi8(&qcpv_h47, &vtable6, &vx2);
    {
      __m256i qcpv_t47;
      qcpo__mm256_xor_si256(&qcpv_t47, &vy2, &qcpv_h47);
      qcp_copy___m256i(&vy2, &qcpv_t47);
    }
    __m256i qcpv_h48;
    qcpo__mm256_shuffle_epi8(&qcpv_h48, &vtable6, &vx3);
    {
      __m256i qcpv_t48;
      qcpo__mm256_xor_si256(&qcpv_t48, &vy3, &qcpv_h48);
      qcp_copy___m256i(&vy3, &qcpv_t48);
    }
    {
      __m256i qcpv_t49;
      qcpo__mm256_sub_epi8(&qcpv_t49, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t49);
    }
    {
      __m256i qcpv_t50;
      qcpo__mm256_sub_epi8(&qcpv_t50, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t50);
    }
    {
      __m256i qcpv_t51;
      qcpo__mm256_sub_epi8(&qcpv_t51, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t51);
    }
    {
      __m256i qcpv_t52;
      qcpo__mm256_sub_epi8(&qcpv_t52, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t52);
    }
    __m256i qcpv_h49;
    qcpo__mm256_shuffle_epi8(&qcpv_h49, &vtable7, &vx0);
    {
      __m256i qcpv_t53;
      qcpo__mm256_xor_si256(&qcpv_t53, &vy0, &qcpv_h49);
      qcp_copy___m256i(&vy0, &qcpv_t53);
    }
    __m256i qcpv_h50;
    qcpo__mm256_shuffle_epi8(&qcpv_h50, &vtable7, &vx1);
    {
      __m256i qcpv_t54;
      qcpo__mm256_xor_si256(&qcpv_t54, &vy1, &qcpv_h50);
      qcp_copy___m256i(&vy1, &qcpv_t54);
    }
    __m256i qcpv_h51;
    qcpo__mm256_shuffle_epi8(&qcpv_h51, &vtable7, &vx2);
    {
      __m256i qcpv_t55;
      qcpo__mm256_xor_si256(&qcpv_t55, &vy2, &qcpv_h51);
      qcp_copy___m256i(&vy2, &qcpv_t55);
    }
    __m256i qcpv_h52;
    qcpo__mm256_shuffle_epi8(&qcpv_h52, &vtable7, &vx3);
    {
      __m256i qcpv_t56;
      qcpo__mm256_xor_si256(&qcpv_t56, &vy3, &qcpv_h52);
      qcp_copy___m256i(&vy3, &qcpv_t56);
    }
    {
      __m256i qcpv_t57;
      qcpo__mm256_sub_epi8(&qcpv_t57, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t57);
    }
    {
      __m256i qcpv_t58;
      qcpo__mm256_sub_epi8(&qcpv_t58, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t58);
    }
    {
      __m256i qcpv_t59;
      qcpo__mm256_sub_epi8(&qcpv_t59, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t59);
    }
    {
      __m256i qcpv_t60;
      qcpo__mm256_sub_epi8(&qcpv_t60, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t60);
    }
    __m256i qcpv_h53;
    qcpo__mm256_shuffle_epi8(&qcpv_h53, &vtable8, &vx0);
    {
      __m256i qcpv_t61;
      qcpo__mm256_xor_si256(&qcpv_t61, &vy0, &qcpv_h53);
      qcp_copy___m256i(&vy0, &qcpv_t61);
    }
    __m256i qcpv_h54;
    qcpo__mm256_shuffle_epi8(&qcpv_h54, &vtable8, &vx1);
    {
      __m256i qcpv_t62;
      qcpo__mm256_xor_si256(&qcpv_t62, &vy1, &qcpv_h54);
      qcp_copy___m256i(&vy1, &qcpv_t62);
    }
    __m256i qcpv_h55;
    qcpo__mm256_shuffle_epi8(&qcpv_h55, &vtable8, &vx2);
    {
      __m256i qcpv_t63;
      qcpo__mm256_xor_si256(&qcpv_t63, &vy2, &qcpv_h55);
      qcp_copy___m256i(&vy2, &qcpv_t63);
    }
    __m256i qcpv_h56;
    qcpo__mm256_shuffle_epi8(&qcpv_h56, &vtable8, &vx3);
    {
      __m256i qcpv_t64;
      qcpo__mm256_xor_si256(&qcpv_t64, &vy3, &qcpv_h56);
      qcp_copy___m256i(&vy3, &qcpv_t64);
    }

    {
      __m256i qcpv_t65;
      qcpo__mm256_subs_epi8(&qcpv_t65, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t65);
    }
    {
      __m256i qcpv_t66;
      qcpo__mm256_subs_epi8(&qcpv_t66, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t66);
    }
    {
      __m256i qcpv_t67;
      qcpo__mm256_subs_epi8(&qcpv_t67, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t67);
    }
    {
      __m256i qcpv_t68;
      qcpo__mm256_subs_epi8(&qcpv_t68, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t68);
    }
    __m256i qcpv_h57;
    qcpo__mm256_shuffle_epi8(&qcpv_h57, &vtable9, &vx0);
    {
      __m256i qcpv_t69;
      qcpo__mm256_xor_si256(&qcpv_t69, &vy0, &qcpv_h57);
      qcp_copy___m256i(&vy0, &qcpv_t69);
    }
    __m256i qcpv_h58;
    qcpo__mm256_shuffle_epi8(&qcpv_h58, &vtable9, &vx1);
    {
      __m256i qcpv_t70;
      qcpo__mm256_xor_si256(&qcpv_t70, &vy1, &qcpv_h58);
      qcp_copy___m256i(&vy1, &qcpv_t70);
    }
    __m256i qcpv_h59;
    qcpo__mm256_shuffle_epi8(&qcpv_h59, &vtable9, &vx2);
    {
      __m256i qcpv_t71;
      qcpo__mm256_xor_si256(&qcpv_t71, &vy2, &qcpv_h59);
      qcp_copy___m256i(&vy2, &qcpv_t71);
    }
    __m256i qcpv_h60;
    qcpo__mm256_shuffle_epi8(&qcpv_h60, &vtable9, &vx3);
    {
      __m256i qcpv_t72;
      qcpo__mm256_xor_si256(&qcpv_t72, &vy3, &qcpv_h60);
      qcp_copy___m256i(&vy3, &qcpv_t72);
    }
    {
      __m256i qcpv_t73;
      qcpo__mm256_subs_epi8(&qcpv_t73, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t73);
    }
    {
      __m256i qcpv_t74;
      qcpo__mm256_subs_epi8(&qcpv_t74, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t74);
    }
    {
      __m256i qcpv_t75;
      qcpo__mm256_subs_epi8(&qcpv_t75, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t75);
    }
    {
      __m256i qcpv_t76;
      qcpo__mm256_subs_epi8(&qcpv_t76, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t76);
    }
    __m256i qcpv_h61;
    qcpo__mm256_shuffle_epi8(&qcpv_h61, &vtableA, &vx0);
    {
      __m256i qcpv_t77;
      qcpo__mm256_xor_si256(&qcpv_t77, &vy0, &qcpv_h61);
      qcp_copy___m256i(&vy0, &qcpv_t77);
    }
    __m256i qcpv_h62;
    qcpo__mm256_shuffle_epi8(&qcpv_h62, &vtableA, &vx1);
    {
      __m256i qcpv_t78;
      qcpo__mm256_xor_si256(&qcpv_t78, &vy1, &qcpv_h62);
      qcp_copy___m256i(&vy1, &qcpv_t78);
    }
    __m256i qcpv_h63;
    qcpo__mm256_shuffle_epi8(&qcpv_h63, &vtableA, &vx2);
    {
      __m256i qcpv_t79;
      qcpo__mm256_xor_si256(&qcpv_t79, &vy2, &qcpv_h63);
      qcp_copy___m256i(&vy2, &qcpv_t79);
    }
    __m256i qcpv_h64;
    qcpo__mm256_shuffle_epi8(&qcpv_h64, &vtableA, &vx3);
    {
      __m256i qcpv_t80;
      qcpo__mm256_xor_si256(&qcpv_t80, &vy3, &qcpv_h64);
      qcp_copy___m256i(&vy3, &qcpv_t80);
    }
    {
      __m256i qcpv_t81;
      qcpo__mm256_subs_epi8(&qcpv_t81, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t81);
    }
    {
      __m256i qcpv_t82;
      qcpo__mm256_subs_epi8(&qcpv_t82, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t82);
    }
    {
      __m256i qcpv_t83;
      qcpo__mm256_subs_epi8(&qcpv_t83, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t83);
    }
    {
      __m256i qcpv_t84;
      qcpo__mm256_subs_epi8(&qcpv_t84, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t84);
    }
    __m256i qcpv_h65;
    qcpo__mm256_shuffle_epi8(&qcpv_h65, &vtableB, &vx0);
    {
      __m256i qcpv_t85;
      qcpo__mm256_xor_si256(&qcpv_t85, &vy0, &qcpv_h65);
      qcp_copy___m256i(&vy0, &qcpv_t85);
    }
    __m256i qcpv_h66;
    qcpo__mm256_shuffle_epi8(&qcpv_h66, &vtableB, &vx1);
    {
      __m256i qcpv_t86;
      qcpo__mm256_xor_si256(&qcpv_t86, &vy1, &qcpv_h66);
      qcp_copy___m256i(&vy1, &qcpv_t86);
    }
    __m256i qcpv_h67;
    qcpo__mm256_shuffle_epi8(&qcpv_h67, &vtableB, &vx2);
    {
      __m256i qcpv_t87;
      qcpo__mm256_xor_si256(&qcpv_t87, &vy2, &qcpv_h67);
      qcp_copy___m256i(&vy2, &qcpv_t87);
    }
    __m256i qcpv_h68;
    qcpo__mm256_shuffle_epi8(&qcpv_h68, &vtableB, &vx3);
    {
      __m256i qcpv_t88;
      qcpo__mm256_xor_si256(&qcpv_t88, &vy3, &qcpv_h68);
      qcp_copy___m256i(&vy3, &qcpv_t88);
    }
    {
      __m256i qcpv_t89;
      qcpo__mm256_subs_epi8(&qcpv_t89, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t89);
    }
    {
      __m256i qcpv_t90;
      qcpo__mm256_subs_epi8(&qcpv_t90, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t90);
    }
    {
      __m256i qcpv_t91;
      qcpo__mm256_subs_epi8(&qcpv_t91, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t91);
    }
    {
      __m256i qcpv_t92;
      qcpo__mm256_subs_epi8(&qcpv_t92, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t92);
    }
    __m256i qcpv_h69;
    qcpo__mm256_shuffle_epi8(&qcpv_h69, &vtableC, &vx0);
    {
      __m256i qcpv_t93;
      qcpo__mm256_xor_si256(&qcpv_t93, &vy0, &qcpv_h69);
      qcp_copy___m256i(&vy0, &qcpv_t93);
    }
    __m256i qcpv_h70;
    qcpo__mm256_shuffle_epi8(&qcpv_h70, &vtableC, &vx1);
    {
      __m256i qcpv_t94;
      qcpo__mm256_xor_si256(&qcpv_t94, &vy1, &qcpv_h70);
      qcp_copy___m256i(&vy1, &qcpv_t94);
    }
    __m256i qcpv_h71;
    qcpo__mm256_shuffle_epi8(&qcpv_h71, &vtableC, &vx2);
    {
      __m256i qcpv_t95;
      qcpo__mm256_xor_si256(&qcpv_t95, &vy2, &qcpv_h71);
      qcp_copy___m256i(&vy2, &qcpv_t95);
    }
    __m256i qcpv_h72;
    qcpo__mm256_shuffle_epi8(&qcpv_h72, &vtableC, &vx3);
    {
      __m256i qcpv_t96;
      qcpo__mm256_xor_si256(&qcpv_t96, &vy3, &qcpv_h72);
      qcp_copy___m256i(&vy3, &qcpv_t96);
    }
    {
      __m256i qcpv_t97;
      qcpo__mm256_subs_epi8(&qcpv_t97, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t97);
    }
    {
      __m256i qcpv_t98;
      qcpo__mm256_subs_epi8(&qcpv_t98, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t98);
    }
    {
      __m256i qcpv_t99;
      qcpo__mm256_subs_epi8(&qcpv_t99, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t99);
    }
    {
      __m256i qcpv_t100;
      qcpo__mm256_subs_epi8(&qcpv_t100, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t100);
    }
    __m256i qcpv_h73;
    qcpo__mm256_shuffle_epi8(&qcpv_h73, &vtableD, &vx0);
    {
      __m256i qcpv_t101;
      qcpo__mm256_xor_si256(&qcpv_t101, &vy0, &qcpv_h73);
      qcp_copy___m256i(&vy0, &qcpv_t101);
    }
    __m256i qcpv_h74;
    qcpo__mm256_shuffle_epi8(&qcpv_h74, &vtableD, &vx1);
    {
      __m256i qcpv_t102;
      qcpo__mm256_xor_si256(&qcpv_t102, &vy1, &qcpv_h74);
      qcp_copy___m256i(&vy1, &qcpv_t102);
    }
    __m256i qcpv_h75;
    qcpo__mm256_shuffle_epi8(&qcpv_h75, &vtableD, &vx2);
    {
      __m256i qcpv_t103;
      qcpo__mm256_xor_si256(&qcpv_t103, &vy2, &qcpv_h75);
      qcp_copy___m256i(&vy2, &qcpv_t103);
    }
    __m256i qcpv_h76;
    qcpo__mm256_shuffle_epi8(&qcpv_h76, &vtableD, &vx3);
    {
      __m256i qcpv_t104;
      qcpo__mm256_xor_si256(&qcpv_t104, &vy3, &qcpv_h76);
      qcp_copy___m256i(&vy3, &qcpv_t104);
    }
    {
      __m256i qcpv_t105;
      qcpo__mm256_subs_epi8(&qcpv_t105, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t105);
    }
    {
      __m256i qcpv_t106;
      qcpo__mm256_subs_epi8(&qcpv_t106, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t106);
    }
    {
      __m256i qcpv_t107;
      qcpo__mm256_subs_epi8(&qcpv_t107, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t107);
    }
    {
      __m256i qcpv_t108;
      qcpo__mm256_subs_epi8(&qcpv_t108, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t108);
    }
    __m256i qcpv_h77;
    qcpo__mm256_shuffle_epi8(&qcpv_h77, &vtableE, &vx0);
    {
      __m256i qcpv_t109;
      qcpo__mm256_xor_si256(&qcpv_t109, &vy0, &qcpv_h77);
      qcp_copy___m256i(&vy0, &qcpv_t109);
    }
    __m256i qcpv_h78;
    qcpo__mm256_shuffle_epi8(&qcpv_h78, &vtableE, &vx1);
    {
      __m256i qcpv_t110;
      qcpo__mm256_xor_si256(&qcpv_t110, &vy1, &qcpv_h78);
      qcp_copy___m256i(&vy1, &qcpv_t110);
    }
    __m256i qcpv_h79;
    qcpo__mm256_shuffle_epi8(&qcpv_h79, &vtableE, &vx2);
    {
      __m256i qcpv_t111;
      qcpo__mm256_xor_si256(&qcpv_t111, &vy2, &qcpv_h79);
      qcp_copy___m256i(&vy2, &qcpv_t111);
    }
    __m256i qcpv_h80;
    qcpo__mm256_shuffle_epi8(&qcpv_h80, &vtableE, &vx3);
    {
      __m256i qcpv_t112;
      qcpo__mm256_xor_si256(&qcpv_t112, &vy3, &qcpv_h80);
      qcp_copy___m256i(&vy3, &qcpv_t112);
    }
    {
      __m256i qcpv_t113;
      qcpo__mm256_subs_epi8(&qcpv_t113, &vx0, &voffset);
      qcp_copy___m256i(&vx0, &qcpv_t113);
    }
    {
      __m256i qcpv_t114;
      qcpo__mm256_subs_epi8(&qcpv_t114, &vx1, &voffset);
      qcp_copy___m256i(&vx1, &qcpv_t114);
    }
    {
      __m256i qcpv_t115;
      qcpo__mm256_subs_epi8(&qcpv_t115, &vx2, &voffset);
      qcp_copy___m256i(&vx2, &qcpv_t115);
    }
    {
      __m256i qcpv_t116;
      qcpo__mm256_subs_epi8(&qcpv_t116, &vx3, &voffset);
      qcp_copy___m256i(&vx3, &qcpv_t116);
    }
    __m256i qcpv_h81;
    qcpo__mm256_shuffle_epi8(&qcpv_h81, &vtableF, &vx0);
    {
      __m256i qcpv_t117;
      qcpo__mm256_xor_si256(&qcpv_t117, &vy0, &qcpv_h81);
      qcp_copy___m256i(&vy0, &qcpv_t117);
    }
    __m256i qcpv_h82;
    qcpo__mm256_shuffle_epi8(&qcpv_h82, &vtableF, &vx1);
    {
      __m256i qcpv_t118;
      qcpo__mm256_xor_si256(&qcpv_t118, &vy1, &qcpv_h82);
      qcp_copy___m256i(&vy1, &qcpv_t118);
    }
    __m256i qcpv_h83;
    qcpo__mm256_shuffle_epi8(&qcpv_h83, &vtableF, &vx2);
    {
      __m256i qcpv_t119;
      qcpo__mm256_xor_si256(&qcpv_t119, &vy2, &qcpv_h83);
      qcp_copy___m256i(&vy2, &qcpv_t119);
    }
    __m256i qcpv_h84;
    qcpo__mm256_shuffle_epi8(&qcpv_h84, &vtableF, &vx3);
    {
      __m256i qcpv_t120;
      qcpo__mm256_xor_si256(&qcpv_t120, &vy3, &qcpv_h84);
      qcp_copy___m256i(&vy3, &qcpv_t120);
    }

    qcpo__mm256_storeu_si256((__m256i*) output, &vy0);
    qcpo__mm256_storeu_si256((__m256i*) (output + 32), &vy1);
    qcpo__mm256_storeu_si256((__m256i*) (output + 64), &vy2);
    qcpo__mm256_storeu_si256((__m256i*) (output + 96), &vy3);
    output += 128;
  }
  for (; batch >= 16 * sizeof(uint8_t); batch -= 16 * sizeof(uint8_t)) {
    __m128i vx;
    qcpo__mm_loadu_si128(&vx, (const __m128i*) input);
    input += 16;

    __m128i qcpv_h85;
    qcpo__mm256_castsi256_si128(&qcpv_h85, &vtable0);
    __m128i vy;
    qcpo__mm_shuffle_epi8(&vy, &qcpv_h85, &vx);

    __m128i qcpv_h86;
    qcpo__mm256_castsi256_si128(&qcpv_h86, &voffset);
    {
      __m128i qcpv_t121;
      qcpo__mm_sub_epi8(&qcpv_t121, &vx, &qcpv_h86);
      qcp_copy___m128i(&vx, &qcpv_t121);
    }
    __m128i qcpv_h87;
    qcpo__mm256_castsi256_si128(&qcpv_h87, &vtable1);
    __m128i qcpv_h88;
    qcpo__mm_shuffle_epi8(&qcpv_h88, &qcpv_h87, &vx);
    {
      __m128i qcpv_t122;
      qcpo__mm_xor_si128(&qcpv_t122, &vy, &qcpv_h88);
      qcp_copy___m128i(&vy, &qcpv_t122);
    }
    __m128i qcpv_h89;
    qcpo__mm256_castsi256_si128(&qcpv_h89, &voffset);
    {
      __m128i qcpv_t123;
      qcpo__mm_sub_epi8(&qcpv_t123, &vx, &qcpv_h89);
      qcp_copy___m128i(&vx, &qcpv_t123);
    }
    __m128i qcpv_h90;
    qcpo__mm256_castsi256_si128(&qcpv_h90, &vtable2);
    __m128i qcpv_h91;
    qcpo__mm_shuffle_epi8(&qcpv_h91, &qcpv_h90, &vx);
    {
      __m128i qcpv_t124;
      qcpo__mm_xor_si128(&qcpv_t124, &vy, &qcpv_h91);
      qcp_copy___m128i(&vy, &qcpv_t124);
    }
    __m128i qcpv_h92;
    qcpo__mm256_castsi256_si128(&qcpv_h92, &voffset);
    {
      __m128i qcpv_t125;
      qcpo__mm_sub_epi8(&qcpv_t125, &vx, &qcpv_h92);
      qcp_copy___m128i(&vx, &qcpv_t125);
    }
    __m128i qcpv_h93;
    qcpo__mm256_castsi256_si128(&qcpv_h93, &vtable3);
    __m128i qcpv_h94;
    qcpo__mm_shuffle_epi8(&qcpv_h94, &qcpv_h93, &vx);
    {
      __m128i qcpv_t126;
      qcpo__mm_xor_si128(&qcpv_t126, &vy, &qcpv_h94);
      qcp_copy___m128i(&vy, &qcpv_t126);
    }
    __m128i qcpv_h95;
    qcpo__mm256_castsi256_si128(&qcpv_h95, &voffset);
    {
      __m128i qcpv_t127;
      qcpo__mm_sub_epi8(&qcpv_t127, &vx, &qcpv_h95);
      qcp_copy___m128i(&vx, &qcpv_t127);
    }
    __m128i qcpv_h96;
    qcpo__mm256_castsi256_si128(&qcpv_h96, &vtable4);
    __m128i qcpv_h97;
    qcpo__mm_shuffle_epi8(&qcpv_h97, &qcpv_h96, &vx);
    {
      __m128i qcpv_t128;
      qcpo__mm_xor_si128(&qcpv_t128, &vy, &qcpv_h97);
      qcp_copy___m128i(&vy, &qcpv_t128);
    }
    __m128i qcpv_h98;
    qcpo__mm256_castsi256_si128(&qcpv_h98, &voffset);
    {
      __m128i qcpv_t129;
      qcpo__mm_sub_epi8(&qcpv_t129, &vx, &qcpv_h98);
      qcp_copy___m128i(&vx, &qcpv_t129);
    }
    __m128i qcpv_h99;
    qcpo__mm256_castsi256_si128(&qcpv_h99, &vtable5);
    __m128i qcpv_h100;
    qcpo__mm_shuffle_epi8(&qcpv_h100, &qcpv_h99, &vx);
    {
      __m128i qcpv_t130;
      qcpo__mm_xor_si128(&qcpv_t130, &vy, &qcpv_h100);
      qcp_copy___m128i(&vy, &qcpv_t130);
    }
    __m128i qcpv_h101;
    qcpo__mm256_castsi256_si128(&qcpv_h101, &voffset);
    {
      __m128i qcpv_t131;
      qcpo__mm_sub_epi8(&qcpv_t131, &vx, &qcpv_h101);
      qcp_copy___m128i(&vx, &qcpv_t131);
    }
    __m128i qcpv_h102;
    qcpo__mm256_castsi256_si128(&qcpv_h102, &vtable6);
    __m128i qcpv_h103;
    qcpo__mm_shuffle_epi8(&qcpv_h103, &qcpv_h102, &vx);
    {
      __m128i qcpv_t132;
      qcpo__mm_xor_si128(&qcpv_t132, &vy, &qcpv_h103);
      qcp_copy___m128i(&vy, &qcpv_t132);
    }
    __m128i qcpv_h104;
    qcpo__mm256_castsi256_si128(&qcpv_h104, &voffset);
    {
      __m128i qcpv_t133;
      qcpo__mm_sub_epi8(&qcpv_t133, &vx, &qcpv_h104);
      qcp_copy___m128i(&vx, &qcpv_t133);
    }
    __m128i qcpv_h105;
    qcpo__mm256_castsi256_si128(&qcpv_h105, &vtable7);
    __m128i qcpv_h106;
    qcpo__mm_shuffle_epi8(&qcpv_h106, &qcpv_h105, &vx);
    {
      __m128i qcpv_t134;
      qcpo__mm_xor_si128(&qcpv_t134, &vy, &qcpv_h106);
      qcp_copy___m128i(&vy, &qcpv_t134);
    }
    __m128i qcpv_h107;
    qcpo__mm256_castsi256_si128(&qcpv_h107, &voffset);
    {
      __m128i qcpv_t135;
      qcpo__mm_sub_epi8(&qcpv_t135, &vx, &qcpv_h107);
      qcp_copy___m128i(&vx, &qcpv_t135);
    }
    __m128i qcpv_h108;
    qcpo__mm256_castsi256_si128(&qcpv_h108, &vtable8);
    __m128i qcpv_h109;
    qcpo__mm_shuffle_epi8(&qcpv_h109, &qcpv_h108, &vx);
    {
      __m128i qcpv_t136;
      qcpo__mm_xor_si128(&qcpv_t136, &vy, &qcpv_h109);
      qcp_copy___m128i(&vy, &qcpv_t136);
    }

    __m128i qcpv_h110;
    qcpo__mm256_castsi256_si128(&qcpv_h110, &voffset);
    {
      __m128i qcpv_t137;
      qcpo__mm_subs_epi8(&qcpv_t137, &vx, &qcpv_h110);
      qcp_copy___m128i(&vx, &qcpv_t137);
    }
    __m128i qcpv_h111;
    qcpo__mm256_castsi256_si128(&qcpv_h111, &vtable9);
    __m128i qcpv_h112;
    qcpo__mm_shuffle_epi8(&qcpv_h112, &qcpv_h111, &vx);
    {
      __m128i qcpv_t138;
      qcpo__mm_xor_si128(&qcpv_t138, &vy, &qcpv_h112);
      qcp_copy___m128i(&vy, &qcpv_t138);
    }
    __m128i qcpv_h113;
    qcpo__mm256_castsi256_si128(&qcpv_h113, &voffset);
    {
      __m128i qcpv_t139;
      qcpo__mm_subs_epi8(&qcpv_t139, &vx, &qcpv_h113);
      qcp_copy___m128i(&vx, &qcpv_t139);
    }
    __m128i qcpv_h114;
    qcpo__mm256_castsi256_si128(&qcpv_h114, &vtableA);
    __m128i qcpv_h115;
    qcpo__mm_shuffle_epi8(&qcpv_h115, &qcpv_h114, &vx);
    {
      __m128i qcpv_t140;
      qcpo__mm_xor_si128(&qcpv_t140, &vy, &qcpv_h115);
      qcp_copy___m128i(&vy, &qcpv_t140);
    }
    __m128i qcpv_h116;
    qcpo__mm256_castsi256_si128(&qcpv_h116, &voffset);
    {
      __m128i qcpv_t141;
      qcpo__mm_subs_epi8(&qcpv_t141, &vx, &qcpv_h116);
      qcp_copy___m128i(&vx, &qcpv_t141);
    }
    __m128i qcpv_h117;
    qcpo__mm256_castsi256_si128(&qcpv_h117, &vtableB);
    __m128i qcpv_h118;
    qcpo__mm_shuffle_epi8(&qcpv_h118, &qcpv_h117, &vx);
    {
      __m128i qcpv_t142;
      qcpo__mm_xor_si128(&qcpv_t142, &vy, &qcpv_h118);
      qcp_copy___m128i(&vy, &qcpv_t142);
    }
    __m128i qcpv_h119;
    qcpo__mm256_castsi256_si128(&qcpv_h119, &voffset);
    {
      __m128i qcpv_t143;
      qcpo__mm_subs_epi8(&qcpv_t143, &vx, &qcpv_h119);
      qcp_copy___m128i(&vx, &qcpv_t143);
    }
    __m128i qcpv_h120;
    qcpo__mm256_castsi256_si128(&qcpv_h120, &vtableC);
    __m128i qcpv_h121;
    qcpo__mm_shuffle_epi8(&qcpv_h121, &qcpv_h120, &vx);
    {
      __m128i qcpv_t144;
      qcpo__mm_xor_si128(&qcpv_t144, &vy, &qcpv_h121);
      qcp_copy___m128i(&vy, &qcpv_t144);
    }
    __m128i qcpv_h122;
    qcpo__mm256_castsi256_si128(&qcpv_h122, &voffset);
    {
      __m128i qcpv_t145;
      qcpo__mm_subs_epi8(&qcpv_t145, &vx, &qcpv_h122);
      qcp_copy___m128i(&vx, &qcpv_t145);
    }
    __m128i qcpv_h123;
    qcpo__mm256_castsi256_si128(&qcpv_h123, &vtableD);
    __m128i qcpv_h124;
    qcpo__mm_shuffle_epi8(&qcpv_h124, &qcpv_h123, &vx);
    {
      __m128i qcpv_t146;
      qcpo__mm_xor_si128(&qcpv_t146, &vy, &qcpv_h124);
      qcp_copy___m128i(&vy, &qcpv_t146);
    }
    __m128i qcpv_h125;
    qcpo__mm256_castsi256_si128(&qcpv_h125, &voffset);
    {
      __m128i qcpv_t147;
      qcpo__mm_subs_epi8(&qcpv_t147, &vx, &qcpv_h125);
      qcp_copy___m128i(&vx, &qcpv_t147);
    }
    __m128i qcpv_h126;
    qcpo__mm256_castsi256_si128(&qcpv_h126, &vtableE);
    __m128i qcpv_h127;
    qcpo__mm_shuffle_epi8(&qcpv_h127, &qcpv_h126, &vx);
    {
      __m128i qcpv_t148;
      qcpo__mm_xor_si128(&qcpv_t148, &vy, &qcpv_h127);
      qcp_copy___m128i(&vy, &qcpv_t148);
    }
    __m128i qcpv_h128;
    qcpo__mm256_castsi256_si128(&qcpv_h128, &voffset);
    {
      __m128i qcpv_t149;
      qcpo__mm_subs_epi8(&qcpv_t149, &vx, &qcpv_h128);
      qcp_copy___m128i(&vx, &qcpv_t149);
    }
    __m128i qcpv_h129;
    qcpo__mm256_castsi256_si128(&qcpv_h129, &vtableF);
    __m128i qcpv_h130;
    qcpo__mm_shuffle_epi8(&qcpv_h130, &qcpv_h129, &vx);
    {
      __m128i qcpv_t150;
      qcpo__mm_xor_si128(&qcpv_t150, &vy, &qcpv_h130);
      qcp_copy___m128i(&vy, &qcpv_t150);
    }

    qcpo__mm_storeu_si128((__m128i*) output, &vy);
    output += 16;
  }
  if XNN_UNLIKELY(batch != 0) {
    __m128i vx;
    qcpo__mm_loadu_si128(&vx, (const __m128i*) input);

    __m128i qcpv_h131;
    qcpo__mm256_castsi256_si128(&qcpv_h131, &vtable0);
    __m128i vy;
    qcpo__mm_shuffle_epi8(&vy, &qcpv_h131, &vx);

    __m128i qcpv_h132;
    qcpo__mm256_castsi256_si128(&qcpv_h132, &voffset);
    {
      __m128i qcpv_t151;
      qcpo__mm_sub_epi8(&qcpv_t151, &vx, &qcpv_h132);
      qcp_copy___m128i(&vx, &qcpv_t151);
    }
    __m128i qcpv_h133;
    qcpo__mm256_castsi256_si128(&qcpv_h133, &vtable1);
    __m128i qcpv_h134;
    qcpo__mm_shuffle_epi8(&qcpv_h134, &qcpv_h133, &vx);
    {
      __m128i qcpv_t152;
      qcpo__mm_xor_si128(&qcpv_t152, &vy, &qcpv_h134);
      qcp_copy___m128i(&vy, &qcpv_t152);
    }
    __m128i qcpv_h135;
    qcpo__mm256_castsi256_si128(&qcpv_h135, &voffset);
    {
      __m128i qcpv_t153;
      qcpo__mm_sub_epi8(&qcpv_t153, &vx, &qcpv_h135);
      qcp_copy___m128i(&vx, &qcpv_t153);
    }
    __m128i qcpv_h136;
    qcpo__mm256_castsi256_si128(&qcpv_h136, &vtable2);
    __m128i qcpv_h137;
    qcpo__mm_shuffle_epi8(&qcpv_h137, &qcpv_h136, &vx);
    {
      __m128i qcpv_t154;
      qcpo__mm_xor_si128(&qcpv_t154, &vy, &qcpv_h137);
      qcp_copy___m128i(&vy, &qcpv_t154);
    }
    __m128i qcpv_h138;
    qcpo__mm256_castsi256_si128(&qcpv_h138, &voffset);
    {
      __m128i qcpv_t155;
      qcpo__mm_sub_epi8(&qcpv_t155, &vx, &qcpv_h138);
      qcp_copy___m128i(&vx, &qcpv_t155);
    }
    __m128i qcpv_h139;
    qcpo__mm256_castsi256_si128(&qcpv_h139, &vtable3);
    __m128i qcpv_h140;
    qcpo__mm_shuffle_epi8(&qcpv_h140, &qcpv_h139, &vx);
    {
      __m128i qcpv_t156;
      qcpo__mm_xor_si128(&qcpv_t156, &vy, &qcpv_h140);
      qcp_copy___m128i(&vy, &qcpv_t156);
    }
    __m128i qcpv_h141;
    qcpo__mm256_castsi256_si128(&qcpv_h141, &voffset);
    {
      __m128i qcpv_t157;
      qcpo__mm_sub_epi8(&qcpv_t157, &vx, &qcpv_h141);
      qcp_copy___m128i(&vx, &qcpv_t157);
    }
    __m128i qcpv_h142;
    qcpo__mm256_castsi256_si128(&qcpv_h142, &vtable4);
    __m128i qcpv_h143;
    qcpo__mm_shuffle_epi8(&qcpv_h143, &qcpv_h142, &vx);
    {
      __m128i qcpv_t158;
      qcpo__mm_xor_si128(&qcpv_t158, &vy, &qcpv_h143);
      qcp_copy___m128i(&vy, &qcpv_t158);
    }
    __m128i qcpv_h144;
    qcpo__mm256_castsi256_si128(&qcpv_h144, &voffset);
    {
      __m128i qcpv_t159;
      qcpo__mm_sub_epi8(&qcpv_t159, &vx, &qcpv_h144);
      qcp_copy___m128i(&vx, &qcpv_t159);
    }
    __m128i qcpv_h145;
    qcpo__mm256_castsi256_si128(&qcpv_h145, &vtable5);
    __m128i qcpv_h146;
    qcpo__mm_shuffle_epi8(&qcpv_h146, &qcpv_h145, &vx);
    {
      __m128i qcpv_t160;
      qcpo__mm_xor_si128(&qcpv_t160, &vy, &qcpv_h146);
      qcp_copy___m128i(&vy, &qcpv_t160);
    }
    __m128i qcpv_h147;
    qcpo__mm256_castsi256_si128(&qcpv_h147, &voffset);
    {
      __m128i qcpv_t161;
      qcpo__mm_sub_epi8(&qcpv_t161, &vx, &qcpv_h147);
      qcp_copy___m128i(&vx, &qcpv_t161);
    }
    __m128i qcpv_h148;
    qcpo__mm256_castsi256_si128(&qcpv_h148, &vtable6);
    __m128i qcpv_h149;
    qcpo__mm_shuffle_epi8(&qcpv_h149, &qcpv_h148, &vx);
    {
      __m128i qcpv_t162;
      qcpo__mm_xor_si128(&qcpv_t162, &vy, &qcpv_h149);
      qcp_copy___m128i(&vy, &qcpv_t162);
    }
    __m128i qcpv_h150;
    qcpo__mm256_castsi256_si128(&qcpv_h150, &voffset);
    {
      __m128i qcpv_t163;
      qcpo__mm_sub_epi8(&qcpv_t163, &vx, &qcpv_h150);
      qcp_copy___m128i(&vx, &qcpv_t163);
    }
    __m128i qcpv_h151;
    qcpo__mm256_castsi256_si128(&qcpv_h151, &vtable7);
    __m128i qcpv_h152;
    qcpo__mm_shuffle_epi8(&qcpv_h152, &qcpv_h151, &vx);
    {
      __m128i qcpv_t164;
      qcpo__mm_xor_si128(&qcpv_t164, &vy, &qcpv_h152);
      qcp_copy___m128i(&vy, &qcpv_t164);
    }
    __m128i qcpv_h153;
    qcpo__mm256_castsi256_si128(&qcpv_h153, &voffset);
    {
      __m128i qcpv_t165;
      qcpo__mm_sub_epi8(&qcpv_t165, &vx, &qcpv_h153);
      qcp_copy___m128i(&vx, &qcpv_t165);
    }
    __m128i qcpv_h154;
    qcpo__mm256_castsi256_si128(&qcpv_h154, &vtable8);
    __m128i qcpv_h155;
    qcpo__mm_shuffle_epi8(&qcpv_h155, &qcpv_h154, &vx);
    {
      __m128i qcpv_t166;
      qcpo__mm_xor_si128(&qcpv_t166, &vy, &qcpv_h155);
      qcp_copy___m128i(&vy, &qcpv_t166);
    }

    __m128i qcpv_h156;
    qcpo__mm256_castsi256_si128(&qcpv_h156, &voffset);
    {
      __m128i qcpv_t167;
      qcpo__mm_subs_epi8(&qcpv_t167, &vx, &qcpv_h156);
      qcp_copy___m128i(&vx, &qcpv_t167);
    }
    __m128i qcpv_h157;
    qcpo__mm256_castsi256_si128(&qcpv_h157, &vtable9);
    __m128i qcpv_h158;
    qcpo__mm_shuffle_epi8(&qcpv_h158, &qcpv_h157, &vx);
    {
      __m128i qcpv_t168;
      qcpo__mm_xor_si128(&qcpv_t168, &vy, &qcpv_h158);
      qcp_copy___m128i(&vy, &qcpv_t168);
    }
    __m128i qcpv_h159;
    qcpo__mm256_castsi256_si128(&qcpv_h159, &voffset);
    {
      __m128i qcpv_t169;
      qcpo__mm_subs_epi8(&qcpv_t169, &vx, &qcpv_h159);
      qcp_copy___m128i(&vx, &qcpv_t169);
    }
    __m128i qcpv_h160;
    qcpo__mm256_castsi256_si128(&qcpv_h160, &vtableA);
    __m128i qcpv_h161;
    qcpo__mm_shuffle_epi8(&qcpv_h161, &qcpv_h160, &vx);
    {
      __m128i qcpv_t170;
      qcpo__mm_xor_si128(&qcpv_t170, &vy, &qcpv_h161);
      qcp_copy___m128i(&vy, &qcpv_t170);
    }
    __m128i qcpv_h162;
    qcpo__mm256_castsi256_si128(&qcpv_h162, &voffset);
    {
      __m128i qcpv_t171;
      qcpo__mm_subs_epi8(&qcpv_t171, &vx, &qcpv_h162);
      qcp_copy___m128i(&vx, &qcpv_t171);
    }
    __m128i qcpv_h163;
    qcpo__mm256_castsi256_si128(&qcpv_h163, &vtableB);
    __m128i qcpv_h164;
    qcpo__mm_shuffle_epi8(&qcpv_h164, &qcpv_h163, &vx);
    {
      __m128i qcpv_t172;
      qcpo__mm_xor_si128(&qcpv_t172, &vy, &qcpv_h164);
      qcp_copy___m128i(&vy, &qcpv_t172);
    }
    __m128i qcpv_h165;
    qcpo__mm256_castsi256_si128(&qcpv_h165, &voffset);
    {
      __m128i qcpv_t173;
      qcpo__mm_subs_epi8(&qcpv_t173, &vx, &qcpv_h165);
      qcp_copy___m128i(&vx, &qcpv_t173);
    }
    __m128i qcpv_h166;
    qcpo__mm256_castsi256_si128(&qcpv_h166, &vtableC);
    __m128i qcpv_h167;
    qcpo__mm_shuffle_epi8(&qcpv_h167, &qcpv_h166, &vx);
    {
      __m128i qcpv_t174;
      qcpo__mm_xor_si128(&qcpv_t174, &vy, &qcpv_h167);
      qcp_copy___m128i(&vy, &qcpv_t174);
    }
    __m128i qcpv_h168;
    qcpo__mm256_castsi256_si128(&qcpv_h168, &voffset);
    {
      __m128i qcpv_t175;
      qcpo__mm_subs_epi8(&qcpv_t175, &vx, &qcpv_h168);
      qcp_copy___m128i(&vx, &qcpv_t175);
    }
    __m128i qcpv_h169;
    qcpo__mm256_castsi256_si128(&qcpv_h169, &vtableD);
    __m128i qcpv_h170;
    qcpo__mm_shuffle_epi8(&qcpv_h170, &qcpv_h169, &vx);
    {
      __m128i qcpv_t176;
      qcpo__mm_xor_si128(&qcpv_t176, &vy, &qcpv_h170);
      qcp_copy___m128i(&vy, &qcpv_t176);
    }
    __m128i qcpv_h171;
    qcpo__mm256_castsi256_si128(&qcpv_h171, &voffset);
    {
      __m128i qcpv_t177;
      qcpo__mm_subs_epi8(&qcpv_t177, &vx, &qcpv_h171);
      qcp_copy___m128i(&vx, &qcpv_t177);
    }
    __m128i qcpv_h172;
    qcpo__mm256_castsi256_si128(&qcpv_h172, &vtableE);
    __m128i qcpv_h173;
    qcpo__mm_shuffle_epi8(&qcpv_h173, &qcpv_h172, &vx);
    {
      __m128i qcpv_t178;
      qcpo__mm_xor_si128(&qcpv_t178, &vy, &qcpv_h173);
      qcp_copy___m128i(&vy, &qcpv_t178);
    }
    __m128i qcpv_h174;
    qcpo__mm256_castsi256_si128(&qcpv_h174, &voffset);
    {
      __m128i qcpv_t179;
      qcpo__mm_subs_epi8(&qcpv_t179, &vx, &qcpv_h174);
      qcp_copy___m128i(&vx, &qcpv_t179);
    }
    __m128i qcpv_h175;
    qcpo__mm256_castsi256_si128(&qcpv_h175, &vtableF);
    __m128i qcpv_h176;
    qcpo__mm_shuffle_epi8(&qcpv_h176, &qcpv_h175, &vx);
    {
      __m128i qcpv_t180;
      qcpo__mm_xor_si128(&qcpv_t180, &vy, &qcpv_h176);
      qcp_copy___m128i(&vy, &qcpv_t180);
    }

    if (batch & (8 * sizeof(uint8_t))) {
      qcpo__mm_storel_epi64((__m128i*) output, &vy);
      __m128i qcpv_dup1;
      qcp_copy___m128i(&qcpv_dup1, &vy);
      {
        __m128i qcpv_t181;
        qcpo__mm_unpackhi_epi64(&qcpv_t181, &vy, &qcpv_dup1);
        qcp_copy___m128i(&vy, &qcpv_t181);
      }
      output += 8;
    }
    if (batch & (4 * sizeof(uint8_t))) {
      qcpo__mm_storeu_si32(output, &vy);
      {
        __m128i qcpv_t182;
        qcpo__mm_srli_epi64(&qcpv_t182, &vy, 32);
        qcp_copy___m128i(&vy, &qcpv_t182);
      }
      output += 4;
    }
    if (batch & (2 * sizeof(uint8_t))) {
      qcpo__mm_storeu_si16(output, &vy);
      {
        __m128i qcpv_t183;
        qcpo__mm_srli_epi32(&qcpv_t183, &vy, 16);
        qcp_copy___m128i(&vy, &qcpv_t183);
      }
      output += 2;
    }
    if (batch & (1 * sizeof(uint8_t))) {
      *output = (uint8_t) qcpo__mm_extract_epi8(&vy, 0);
    }
  }
}
