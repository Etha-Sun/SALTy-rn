"""Kernel family definitions of the s8/u8 rmin/rmax/rminmax packages: names, contracts, invariants.
Everything textual that depends on (type, operation) is generated here from one place."""

TYPES = {
    's8': dict(ARR='CharArray', ST='char', CT='int8_t', LO='-128', HI='127', V8='vint8m8_t', V1='vint8m1_t', U=''),
    'u8': dict(ARR='UCharArray', ST='unsigned char', CT='uint8_t', LO='0', HI='255', V8='vuint8m8_t', V1='vuint8m1_t', U='VEK_U8'),
}
OPS = {'rmin': ['min'], 'rmax': ['max'], 'rminmax': ['min', 'max']}
OUT1 = 'output + 1'


class K:
    def __init__(self, key):
        self.key = key
        self.t, self.op = key.split('-')
        self.ty = TYPES[self.t]
        self.ops = OPS[self.op]
        self.neon_fn = 'xnn_%s_%s_ukernel__neon_u32_acc2' % (self.t, self.op)
        self.rvv_fn = 'xnn_%s_%s_ukernel__rvv_u8v' % (self.t, self.op)
        self.neon_src = 'impl/%s-neon-u32-acc2.c' % key
        self.rvv_src = 'impl/%s-rvv-u8v.c' % key
        self.tu_src = 'variants/%s-rvv-u8v.tu.c' % key
        self.neon_hdr = 'impl/%s-neon.h' % self.t
        self.two = self.op == 'rminmax'

    def sig(self, fn):
        c = self.ty['CT']
        return 'void %s(size_t batch, const %s* input, %s* output, const void* params)' % (fn, c, c)

    def contract(self):
        ty = self.ty
        A, ST = ty['ARR'], ty['ST']

        def rng(v):
            return '%s <= %s && %s <= %s' % (ty['LO'], v, v, ty['HI'])
        if not self.two:
            o = self.ops[0]
            return ('/*@ With (A : list Z) (Init : Z)\n'
                    '    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&\n'
                    '            %s &&\n'
                    '            %s::full(input, batch, A) * store(output, %s, Init)\n'
                    '    Ensure %s::full(input@pre, batch@pre, A) *\n'
                    '           store(output@pre, %s, r%s_values(Init, batch@pre, A)) */') % (rng('Init'), A, ST, A, ST, o)
        return ('/*@ With (A : list Z) (Imin : Z) (Imax : Z)\n'
                '    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&\n'
                '            %s && %s &&\n'
                '            %s::full(input, batch, A) * store(output, %s, Imin) * store(%s, %s, Imax)\n'
                '    Ensure %s::full(input@pre, batch@pre, A) *\n'
                '           store(output@pre, %s, rmin_values(Imin, batch@pre, A)) *\n'
                '           store(%s, %s, rmax_values(Imax, batch@pre, A)) */') % (
                    rng('Imin'), rng('Imax'), A, ST, OUT1, ST, A, ST, OUT1.replace('output', 'output@pre'), ST)

    def rvv_inv(self, N):
        ty = self.ty
        A, ST = ty['ARR'], ty['ST']
        common = ('k == batch@pre - batch && 0 <= batch && batch <= batch@pre &&\n'
                  '        input == input@pre + k && output == output@pre &&\n'
                  '        1 <= vlmax && vlmax <= %d && vlmax <= k && vl_room(%d, batch, vlmax) &&\n'
                  '        Zlength(A) == batch@pre && ') % (N, N)
        frame = ('        %s::full(input@pre, k, sublist(0, k, A)) *\n'
                 '        %s::full(input, batch, sublist(k, batch@pre, A)) *\n') % (A, A)
        if not self.two:
            o = self.ops[0]
            inv = 'mx_inv' if o == 'max' else 'mn_inv'
            acc = 'vmax' if o == 'max' else 'vmin'
            return ('  /*@ Inv exists k V,\n        %sZlength(V) == %d && %s(sublist(0, k, A), vlmax, V) &&\n%s'
                    '        store(output@pre, %s, Init) *\n'
                    '        %s::full(%s.s, %d, V) */\n') % (common, N, inv, frame, ST, A, acc, N)
        return ('  /*@ Inv exists k V W,\n        %sZlength(V) == %d && Zlength(W) == %d &&\n'
                '        mn_inv(sublist(0, k, A), vlmax, V) && mx_inv(sublist(0, k, A), vlmax, W) &&\n%s'
                '        store(output@pre, %s, Imin) * store(%s, %s, Imax) *\n'
                '        %s::full(vmin.s, %d, V) * %s::full(vmax.s, %d, W) */\n') % (
                    common, N, N, frame, ST, OUT1.replace('output', 'output@pre'), ST, A, N, A, N)
