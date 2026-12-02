"""Shared text of the kernel contracts: used by the kernel units (neon_unit.py / avx_unit.py) and by the bridge units."""


def params_of(S):
    CT = 'char' if S == 's8' else 'unsigned char'
    ARR = 'CharArray' if S == 's8' else 'UCharArray'
    LO, HI = ('-128', '127') if S == 's8' else ('0', '255')
    PI = 'int' if S == 's8' else 'unsigned int'
    return CT, ARR, LO, HI, PI


def kernel_contract(S, out_fn):
    """The With/Require/Ensure comment of xnn_<S>_vclamp_ukernel__{neon_u64,avx2_u128}; out_fn = a_out or b8s_out/b8u_out."""
    CT, ARR, LO, HI, PI = params_of(S)
    return f'''/*@ With (L : list Z) (lo : Z) (hi : Z)
    Require 0 < batch && batch + 15 <= 9223372036854775807 && input != 0 && output != 0 &&
            {LO} <= lo && lo <= {HI} && {LO} <= hi && hi <= {HI} &&
            {ARR}::full(input, batch + 15, L) * {ARR}::undef_full(output, batch) *
            store(&(params->scalar.min), {PI}, lo) * store(&(params->scalar.max), {PI}, hi)
    Ensure {ARR}::full(input@pre, batch@pre + 15, L) * {ARR}::full(output@pre, batch@pre, {out_fn}(lo, hi, batch@pre, L, batch@pre)) *
           store(&(params@pre->scalar.min), {PI}, lo) * store(&(params@pre->scalar.max), {PI}, hi) */'''


def kernel_signature(S, isa):
    CT, ARR, LO, HI, PI = params_of(S)
    el = 'int8_t' if S == 's8' else 'uint8_t'
    name = f'xnn_{S}_vclamp_ukernel__' + ('neon_u64' if isa == 'neon' else 'avx2_u128')
    return f'''void {name}(
    size_t batch,
    const {el}* input,
    {el}* output,
    const struct xnn_{S}_minmax_params* restrict params)'''
