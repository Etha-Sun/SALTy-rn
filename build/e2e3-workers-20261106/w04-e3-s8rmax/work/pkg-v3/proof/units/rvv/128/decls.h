void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;

size_t __riscv_vsetvl_e8m8(size_t avl)
/*@ Require 0 < avl && avl <= INT64_MAX && emp
    Ensure vsetvl_rel(128, avl@pre, __return) && 1 <= __return && __return <= avl@pre && emp */;

void qcp_p_copy_vint8m8_t(vint8m8_t *qcp_r, const vint8m8_t *qcp_a)
/*@ With (V : list Z) (W : list Z)
    Require CharArray::full(qcp_a->s, 128, V) * CharArray::full(qcp_r->s, 128, W)
    Ensure CharArray::full(qcp_a@pre->s, 128, V) * CharArray::full(qcp_r@pre->s, 128, V) */;

void qcp_p_vle8_v_i8m8(vint8m8_t *qcp_r, const int8_t *qcp_a0, size_t qcp_a1)
/*@ With (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= n && qcp_a1 <= 128 &&
            CharArray::full(qcp_a0, n, L) * CharArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           CharArray::full(qcp_a0@pre, n, L) *
           CharArray::full(qcp_r@pre->s, 128, app(sublist(0, qcp_a1@pre, L), T)) */;

void qcp_p_vmax_vv_i8m8_tu(vint8m8_t *qcp_r, const vint8m8_t *qcp_a0, const vint8m8_t *qcp_a1, const vint8m8_t *qcp_a2, size_t qcp_a3)
/*@ With (M : list Z) (Y : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= 128 &&
            CharArray::undef_full(qcp_r->s, 128) * CharArray::full(qcp_a1->s, 128, M) * CharArray::full(qcp_a2->s, 128, Y)
    Ensure CharArray::full(qcp_a1@pre->s, 128, M) * CharArray::full(qcp_a2@pre->s, 128, Y) *
           CharArray::full(qcp_r@pre->s, 128, vmax_tu_list(qcp_a3@pre, M, Y)) */;

void qcp_p_vle8_v_i8m1(vint8m1_t *qcp_r, const signed char *qcp_a0, size_t qcp_a1)
/*@ With (x : Z)
    Require qcp_a1 == 1 && store(qcp_a0, char, x) * CharArray::undef_full(qcp_r->s, 16)
    Ensure exists T, Zlength(T) == 16 - 1 &&
           store(qcp_a0@pre, char, x) * CharArray::full(qcp_r@pre->s, 16, cons(x, T)) */;

void qcp_p_vredmax(vint8m1_t *qcp_r, const vint8m8_t *qcp_a0, const vint8m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z) (B : list Z)
    Require 0 < qcp_a2 && qcp_a2 <= 128 &&
            CharArray::undef_full(qcp_r->s, 16) * CharArray::full(qcp_a0->s, 128, V) * CharArray::full(qcp_a1->s, 16, B)
    Ensure exists T, Zlength(T) == 16 - 1 &&
           CharArray::full(qcp_a0@pre->s, 128, V) * CharArray::full(qcp_a1@pre->s, 16, B) *
           CharArray::full(qcp_r@pre->s, 16, cons(rmax_fold(Znth(0, B, 0), sublist(0, qcp_a2@pre, V)), T)) */;

signed char qcp_p_vmv_x_s_i8m1_i8(const vint8m1_t *qcp_a0)
/*@ With (B : list Z)
    Require CharArray::full(qcp_a0->s, 16, B)
    Ensure __return == Znth(0, B, 0) && CharArray::full(qcp_a0@pre->s, 16, B) */;
