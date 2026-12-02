/* Shared AArch64 NEON intrinsic contracts for the rule tool's out-parameter form (X-C), one library for every kernel of the ISA.
   float32x4_t = struct of four `unsigned int` lanes (the 32-bit IEEE pattern of each float lane, QCP-001); float32x2_t = one
   `unsigned long long` (lane k = bits [32k, 32k+32), little endian).  Every contract is functional: each written lane is a named Coq
   function of contracts/neon/NeonLanes.v applied to the operand lanes (no False, no existential).  There are no function bodies:
   faithfulness to the real instructions is evidenced by the differential tests (proof/difftest/neon_dt.c), not proved. */

void qcpo_vld1q_dup_f32(float32x4_t *qcp_r, const float *a0)
/*@ With (x : fp32)
    Require undef_data_at(&(qcp_r->s0),unsigned int) * undef_data_at(&(qcp_r->s1),unsigned int) * undef_data_at(&(qcp_r->s2),unsigned int) * undef_data_at(&(qcp_r->s3),unsigned int) * store(a0,float,x)
    Ensure store(a0@pre,float,x) * store(&(qcp_r@pre->s0),unsigned int,bits32(x)) * store(&(qcp_r@pre->s1),unsigned int,bits32(x)) * store(&(qcp_r@pre->s2),unsigned int,bits32(x)) * store(&(qcp_r@pre->s3),unsigned int,bits32(x)) */;

void qcpo_vld1q_f32(float32x4_t *qcp_r, const float *a0)
/*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32)
    Require 0 <= idx && idx + 4 <= n && a0 == base + idx * sizeof(float) && FloatArray::full(base, n, L) * undef_data_at(&(qcp_r->s0),unsigned int) * undef_data_at(&(qcp_r->s1),unsigned int) * undef_data_at(&(qcp_r->s2),unsigned int) * undef_data_at(&(qcp_r->s3),unsigned int)
    Ensure FloatArray::full(base, n, L) * store(&(qcp_r@pre->s0),unsigned int,bits32(Znth(idx + 0, L, fz))) * store(&(qcp_r@pre->s1),unsigned int,bits32(Znth(idx + 1, L, fz))) * store(&(qcp_r@pre->s2),unsigned int,bits32(Znth(idx + 2, L, fz))) * store(&(qcp_r@pre->s3),unsigned int,bits32(Znth(idx + 3, L, fz))) */;

void qcpo_vmaxq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1)
/*@ With (x0:Z) (x1:Z) (x2:Z) (x3:Z) (y0:Z) (y1:Z) (y2:Z) (y3:Z)
    Require undef_data_at(&(qcp_r->s0),unsigned int) * undef_data_at(&(qcp_r->s1),unsigned int) * undef_data_at(&(qcp_r->s2),unsigned int) * undef_data_at(&(qcp_r->s3),unsigned int) * store(&(a0->s0),unsigned int,x0) * store(&(a0->s1),unsigned int,x1) * store(&(a0->s2),unsigned int,x2) * store(&(a0->s3),unsigned int,x3) * store(&(a1->s0),unsigned int,y0) * store(&(a1->s1),unsigned int,y1) * store(&(a1->s2),unsigned int,y2) * store(&(a1->s3),unsigned int,y3)
    Ensure store(&(a0@pre->s0),unsigned int,x0) * store(&(a0@pre->s1),unsigned int,x1) * store(&(a0@pre->s2),unsigned int,x2) * store(&(a0@pre->s3),unsigned int,x3) * store(&(a1@pre->s0),unsigned int,y0) * store(&(a1@pre->s1),unsigned int,y1) * store(&(a1@pre->s2),unsigned int,y2) * store(&(a1@pre->s3),unsigned int,y3) * store(&(qcp_r@pre->s0),unsigned int,neon_fmax(x0, y0)) * store(&(qcp_r@pre->s1),unsigned int,neon_fmax(x1, y1)) * store(&(qcp_r@pre->s2),unsigned int,neon_fmax(x2, y2)) * store(&(qcp_r@pre->s3),unsigned int,neon_fmax(x3, y3)) */;

void qcpo_vget_low_f32(float32x2_t *qcp_r, const float32x4_t *a0)
/*@ With (x0:Z) (x1:Z) (x2:Z) (x3:Z)
    Require undef_data_at(qcp_r,unsigned long long) * store(&(a0->s0),unsigned int,x0) * store(&(a0->s1),unsigned int,x1) * store(&(a0->s2),unsigned int,x2) * store(&(a0->s3),unsigned int,x3)
    Ensure store(&(a0@pre->s0),unsigned int,x0) * store(&(a0@pre->s1),unsigned int,x1) * store(&(a0@pre->s2),unsigned int,x2) * store(&(a0@pre->s3),unsigned int,x3) * store(qcp_r@pre,unsigned long long,pack32(x0, x1)) */;

void qcpo_vget_high_f32(float32x2_t *qcp_r, const float32x4_t *a0)
/*@ With (x0:Z) (x1:Z) (x2:Z) (x3:Z)
    Require undef_data_at(qcp_r,unsigned long long) * store(&(a0->s0),unsigned int,x0) * store(&(a0->s1),unsigned int,x1) * store(&(a0->s2),unsigned int,x2) * store(&(a0->s3),unsigned int,x3)
    Ensure store(&(a0@pre->s0),unsigned int,x0) * store(&(a0@pre->s1),unsigned int,x1) * store(&(a0@pre->s2),unsigned int,x2) * store(&(a0@pre->s3),unsigned int,x3) * store(qcp_r@pre,unsigned long long,pack32(x2, x3)) */;

void qcpo_vmax_f32(float32x2_t *qcp_r, const float32x2_t *a0, const float32x2_t *a1)
/*@ With (a:Z) (b:Z)
    Require undef_data_at(qcp_r,unsigned long long) * store(a0,unsigned long long,a) * store(a1,unsigned long long,b)
    Ensure store(a0@pre,unsigned long long,a) * store(a1@pre,unsigned long long,b) * store(qcp_r@pre,unsigned long long,pack32(neon_fmax(lane32(a, 0), lane32(b, 0)), neon_fmax(lane32(a, 1), lane32(b, 1)))) */;

void qcpo_vpmax_f32(float32x2_t *qcp_r, const float32x2_t *a0, const float32x2_t *a1)
/*@ With (a:Z) (b:Z)
    Require undef_data_at(qcp_r,unsigned long long) * store(a0,unsigned long long,a) * store(a1,unsigned long long,b)
    Ensure store(a0@pre,unsigned long long,a) * store(a1@pre,unsigned long long,b) * store(qcp_r@pre,unsigned long long,pack32(neon_fmax(lane32(a, 0), lane32(a, 1)), neon_fmax(lane32(b, 0), lane32(b, 1)))) */;

void qcpo_vld1_f32(float32x2_t *qcp_r, const float *a0)
/*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32)
    Require 0 <= idx && idx + 2 <= n && a0 == base + idx * sizeof(float) && FloatArray::full(base, n, L) * undef_data_at(qcp_r,unsigned long long)
    Ensure FloatArray::full(base, n, L) * store(qcp_r@pre,unsigned long long,pack32(bits32(Znth(idx, L, fz)), bits32(Znth(idx + 1, L, fz)))) */;

void qcpo_vld1_dup_f32(float32x2_t *qcp_r, const float *a0)
/*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32)
    Require 0 <= idx && idx + 1 <= n && a0 == base + idx * sizeof(float) && FloatArray::full(base, n, L) * undef_data_at(qcp_r,unsigned long long)
    Ensure FloatArray::full(base, n, L) * store(qcp_r@pre,unsigned long long,pack32(bits32(Znth(idx, L, fz)), bits32(Znth(idx, L, fz)))) */;

float qcpo_vget_lane_f32(const float32x2_t *a0, int a1)
/*@ With (v:Z)
    Require 0 <= a1 && a1 < 2 && store(a0,unsigned long long,v)
    Ensure bits32(__return) == lane32(v, a1@pre) && store(a0@pre,unsigned long long,v) */;

void qcp_copy_float32x4_t(float32x4_t *dst, const float32x4_t *src)
/*@ With (x0:Z) (x1:Z) (x2:Z) (x3:Z)
    Require undef_data_at(&(dst->s0),unsigned int) * undef_data_at(&(dst->s1),unsigned int) * undef_data_at(&(dst->s2),unsigned int) * undef_data_at(&(dst->s3),unsigned int) * store(&(src->s0),unsigned int,x0) * store(&(src->s1),unsigned int,x1) * store(&(src->s2),unsigned int,x2) * store(&(src->s3),unsigned int,x3)
    Ensure store(&(src@pre->s0),unsigned int,x0) * store(&(src@pre->s1),unsigned int,x1) * store(&(src@pre->s2),unsigned int,x2) * store(&(src@pre->s3),unsigned int,x3) * store(&(dst@pre->s0),unsigned int,x0) * store(&(dst@pre->s1),unsigned int,x1) * store(&(dst@pre->s2),unsigned int,x2) * store(&(dst@pre->s3),unsigned int,x3) */;

void qcp_copy_float32x2_t(float32x2_t *dst, const float32x2_t *src)
/*@ With (a:Z)
    Require undef_data_at(dst,unsigned long long) * store(src,unsigned long long,a)
    Ensure store(src@pre,unsigned long long,a) * store(dst@pre,unsigned long long,a) */;
