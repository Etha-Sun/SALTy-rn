"""Single source of truth for the x86 unified contract library: every register-level intrinsic with its C prototype
shape, its Coq vector-level definition (over X86Base lane functions) and its class.
  cls: det   = deterministic named function; rel = NaN-relation contract (exists R, R_<name>(...)); ex = undefined bits
Memory intrinsics are described in memops.py."""

T = {'ps': ('__m256', 8), 'pi': ('__m256i', 8), 'ps4': ('__m128', 4), 'pi4': ('__m128i', 4)}
OPS = []


def op(cname, ret, params, coq, cls='det', coq_args=None, doc=''):
    """ret: 'm256'|'m256i'|'m128'|'m128i'|'int'|'float'; params: list of 'm256'|'m256i'|'m128'|'m128i'|'imm'|'int'|'char'|'short'|'ll'|'float'
    coq: body of the vector-level function; arguments are named X0.. for registers and I for the immediate/scalar."""
    OPS.append(dict(cname=cname, ret=ret, params=params, coq=coq, cls=cls, doc=doc))


W = {'m256': 8, 'm256i': 8, 'm128': 4, 'm128i': 4, 'm256d': 8, 'm128d': 4}

# ---------------------------------------------------------------- float arithmetic
op('_mm256_add_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_add_ps X0 X1', 'rel')
op('_mm256_mul_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_mul_ps X0 X1', 'rel')
op('_mm256_sub_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_sub_ps X0 X1')
op('_mm256_div_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_div_ps X0 X1')
op('_mm256_sqrt_ps', 'm256', ['m256'], 'lw1 8 l_sqrt_ps X0')
op('_mm256_max_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_max_ps X0 X1')
op('_mm256_min_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_min_ps X0 X1')
op('_mm256_cmp_ps', 'm256', ['m256', 'm256', 'imm'], 'lw2 8 (l_cmp_ps I) X0 X1')
op('_mm256_fmadd_ps', 'm256', ['m256', 'm256', 'm256'], 'lw3 8 l_fmadd_ps X0 X1 X2', 'rel')
op('_mm256_fmsub_ps', 'm256', ['m256', 'm256', 'm256'], 'lw3 8 l_fmsub_ps X0 X1 X2', 'rel')
op('_mm256_fnmadd_ps', 'm256', ['m256', 'm256', 'm256'], 'lw3 8 l_fnmadd_ps X0 X1 X2', 'rel')
op('_mm_add_ps', 'm128', ['m128', 'm128'], 'lw2 4 l_add_ps X0 X1', 'rel')
op('_mm_mul_ps', 'm128', ['m128', 'm128'], 'lw2 4 l_mul_ps X0 X1', 'rel')
op('_mm_sub_ps', 'm128', ['m128', 'm128'], 'lw2 4 l_sub_ps X0 X1')
op('_mm_max_ps', 'm128', ['m128', 'm128'], 'lw2 4 l_max_ps X0 X1')
op('_mm_max_ss', 'm128', ['m128', 'm128'], 'agen 4 (fun j => if j =? 0 then l_max_ps (Znth 0 X0 0) (Znth 0 X1 0) else Znth j X0 0)')
op('_mm256_cvtepi32_ps', 'm256', ['m256i'], 'lw1 8 l_cvtepi32_ps X0')
# ---------------------------------------------------------------- bitwise / blend
op('_mm256_and_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_and X0 X1')
op('_mm256_or_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_or X0 X1')
op('_mm256_andnot_ps', 'm256', ['m256', 'm256'], 'lw2 8 l_andnot X0 X1')
op('_mm256_xor_si256', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_xor X0 X1')
op('_mm_xor_si128', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_xor X0 X1')
op('_mm256_blendv_ps', 'm256', ['m256', 'm256', 'm256'], 'lw3 8 l_blendv_ps X0 X1 X2')
op('_mm256_blendv_epi8', 'm256i', ['m256i', 'm256i', 'm256i'], 'lw3 8 l_blendv_epi8 X0 X1 X2')
# ---------------------------------------------------------------- integer
op('_mm256_add_epi32', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_add_epi32 X0 X1')
op('_mm256_sub_epi32', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_sub_epi32 X0 X1')
op('_mm256_mullo_epi32', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_mullo_epi32 X0 X1')
op('_mm256_cmpgt_epi32', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_cmpgt_epi32 X0 X1')
op('_mm256_slli_epi32', 'm256i', ['m256i', 'imm'], 'lw1 8 (l_slli_epi32 I) X0')
op('_mm_slli_epi32', 'm128i', ['m128i', 'imm'], 'lw1 4 (l_slli_epi32 I) X0')
op('_mm_srli_epi32', 'm128i', ['m128i', 'imm'], 'lw1 4 (l_srli_epi32 I) X0')
op('_mm_srli_epi64', 'm128i', ['m128i', 'imm'],
   'agen 4 (fun j => let q := j / 2 in let w := Znth (2 * q) X0 0 + M32 * Znth (2 * q + 1) X0 0 in '
   'let r := if I <? 64 then w / 2 ^ I else 0 in if j mod 2 =? 0 then r mod M32 else r / M32)')
op('_mm256_sra_epi32', 'm256i', ['m256i', 'm128i'], 'lw1 8 (l_sra_epi32 (Znth 0 X1 0 + M32 * Znth 1 X1 0)) X0')
op('_mm256_max_epu8', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_max_epu8 X0 X1')
op('_mm256_min_epu8', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_min_epu8 X0 X1')
op('_mm256_max_epi8', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_max_epi8 X0 X1')
op('_mm256_min_epi8', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_min_epi8 X0 X1')
op('_mm_max_epu8', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_max_epu8 X0 X1')
op('_mm_min_epu8', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_min_epu8 X0 X1')
op('_mm_max_epi8', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_max_epi8 X0 X1')
op('_mm_min_epi8', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_min_epi8 X0 X1')
op('_mm256_sub_epi8', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_sub_epi8 X0 X1')
op('_mm_sub_epi8', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_sub_epi8 X0 X1')
op('_mm256_subs_epi8', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_subs_epi8 X0 X1')
op('_mm_subs_epi8', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_subs_epi8 X0 X1')
op('_mm256_adds_epi16', 'm256i', ['m256i', 'm256i'], 'lw2 8 l_adds_epi16 X0 X1')
op('_mm_adds_epi16', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_adds_epi16 X0 X1')
_shuf = ('agen {n} (fun j => let g := j / 4 in let pb := fun t => let c := byte (Znth (j) X1 0) t in '
         'if 128 <=? c then 0 else byte (Znth (4 * g + (c mod 16) / 4) X0 0) ((c mod 16) mod 4) in pk4 (pb 0) (pb 1) (pb 2) (pb 3))')
op('_mm256_shuffle_epi8', 'm256i', ['m256i', 'm256i'], _shuf.format(n=8))
op('_mm_shuffle_epi8', 'm128i', ['m128i', 'm128i'], _shuf.format(n=4))
op('_mm_packs_epi16', 'm128i', ['m128i', 'm128i'],
   'agen 4 (fun j => let pb := fun k => sat8 (s16 (half (Znth ((k mod 8) / 2) (if k <? 8 then X0 else X1) 0) ((k mod 8) mod 2))) in '
   'pk4 (pb (4 * j)) (pb (4 * j + 1)) (pb (4 * j + 2)) (pb (4 * j + 3)))')
_p32 = ('agen {n} (fun j => let g := j / 4 in let jj := j mod 4 in let ph := fun k => sat16 (s32 (Znth (4 * g + k mod 4) '
        '(if k <? 4 then X0 else X1) 0)) in pk2 (ph (2 * jj)) (ph (2 * jj + 1)))')
op('_mm_packs_epi32', 'm128i', ['m128i', 'm128i'], _p32.format(n=4))
op('_mm256_packs_epi32', 'm256i', ['m256i', 'm256i'], _p32.format(n=8))
op('_mm256_cvtepi8_epi32', 'm256i', ['m128i'], 'agen 8 (fun j => u32 (s8 (byte (Znth (j / 4) X0 0) (j mod 4))))')
op('_mm256_permutevar_ps', 'm256', ['m256', 'm256i'], 'agen 8 (fun i => Znth (4 * (i / 4) + (Znth i X1 0 mod 4)) X0 0)')
# ---------------------------------------------------------------- shuffles / moves / casts
op('_mm_movehl_ps', 'm128', ['m128', 'm128'], 'agen 4 (fun j => if j <? 2 then Znth (j + 2) X1 0 else Znth j X0 0)')
op('_mm_movelh_ps', 'm128', ['m128', 'm128'], 'agen 4 (fun j => if j <? 2 then Znth j X0 0 else Znth (j - 2) X1 0)')
op('_mm_unpacklo_ps', 'm128', ['m128', 'm128'], 'agen 4 (fun j => Znth (j / 2) (if j mod 2 =? 0 then X0 else X1) 0)')
op('_mm_unpackhi_ps', 'm128', ['m128', 'm128'], 'agen 4 (fun j => Znth (2 + j / 2) (if j mod 2 =? 0 then X0 else X1) 0)')
op('_mm_unpackhi_epi64', 'm128i', ['m128i', 'm128i'], 'agen 4 (fun j => if j <? 2 then Znth (2 + j) X0 0 else Znth j X1 0)')
op('_mm_movehdup_ps', 'm128', ['m128'], 'agen 4 (fun j => Znth (2 * (j / 2) + 1) X0 0)')
op('_mm_shuffle_epi32', 'm128i', ['m128i', 'imm'], 'agen 4 (fun j => Znth ((I / 4 ^ j) mod 4) X0 0)')
op('_mm256_castps256_ps128', 'm128', ['m256'], 'agen 4 (fun j => Znth j X0 0)')
op('_mm256_castsi256_si128', 'm128i', ['m256i'], 'agen 4 (fun j => Znth j X0 0)')
op('_mm256_castps_si256', 'm256i', ['m256'], 'lw1 8 (fun a => a) X0')
op('_mm256_castsi256_ps', 'm256', ['m256i'], 'lw1 8 (fun a => a) X0')
op('_mm_castps_si128', 'm128i', ['m128'], 'lw1 4 (fun a => a) X0')
op('_mm_castsi128_ps', 'm128', ['m128i'], 'lw1 4 (fun a => a) X0')
op('_mm256_extractf128_ps', 'm128', ['m256', 'imm'], 'agen 4 (fun j => Znth (4 * (I mod 2) + j) X0 0)')
op('_mm256_extractf128_si256', 'm128i', ['m256i', 'imm'], 'agen 4 (fun j => Znth (4 * (I mod 2) + j) X0 0)')
op('_mm256_extracti128_si256', 'm128i', ['m256i', 'imm'], 'agen 4 (fun j => Znth (4 * (I mod 2) + j) X0 0)')
op('_mm256_insertf128_ps', 'm256', ['m256', 'm128', 'imm'], 'agen 8 (fun j => if j / 4 =? I mod 2 then Znth (j mod 4) X1 0 else Znth j X0 0)')
op('_mm256_insertf128_si256', 'm256i', ['m256i', 'm128i', 'imm'], 'agen 8 (fun j => if j / 4 =? I mod 2 then Znth (j mod 4) X1 0 else Znth j X0 0)')
op('_mm256_broadcastsi128_si256', 'm256i', ['m128i'], 'agen 8 (fun j => Znth (j mod 4) X0 0)')
# ---------------------------------------------------------------- constructors
op('_mm256_set1_ps', 'm256', ['float'], 'agen 8 (fun _ => bits32 I)')
op('_mm256_set1_epi32', 'm256i', ['int'], 'agen 8 (fun _ => u32 I)')
op('_mm256_set1_epi8', 'm256i', ['char'], 'agen 8 (fun _ => pk4 I I I I)')
op('_mm256_set1_epi16', 'm256i', ['short'], 'agen 8 (fun _ => pk2 I I)')
op('_mm_set1_epi8', 'm128i', ['char'], 'agen 4 (fun _ => pk4 I I I I)')
op('_mm_set1_epi64x', 'm128i', ['ll'], 'agen 4 (fun j => if j mod 2 =? 0 then I mod M32 else (I / M32) mod M32)')
op('_mm256_setzero_si256', 'm256i', [], 'agen 8 (fun _ => 0)')
op('_mm_setzero_ps', 'm128', [], 'agen 4 (fun _ => 0)')
# ---------------------------------------------------------------- scalar results
op('_mm_cvtsi128_si32', 'int', ['m128i'], 's32 (Znth 0 X0 0)')
op('_mm_extract_epi8', 'int', ['m128i', 'imm'], 'byte (Znth ((I mod 16) / 4) X0 0) (I mod 4)')
op('_mm_cvtss_f32', 'float', ['m128'], 'Znth 0 X0 0')
# ---------------------------------------------------------------- undefined bits (exists)
op('_mm256_castps128_ps256', 'm256', ['m128'], 'agen 4 (fun j => Znth j X0 0)', 'ex')
op('_mm256_castsi128_si256', 'm256i', ['m128i'], 'agen 4 (fun j => Znth j X0 0)', 'ex')
op('_mm_undefined_ps', 'm128', [], 'agen 0 (fun j => j)', 'ex')

# exclusive upper bound of the immediate (the compilers reject larger constants; semantics only defined on this range)
IMM_MAX = {'_mm256_cmp_ps': 32, '_mm256_extractf128_ps': 2, '_mm256_extractf128_si256': 2, '_mm256_extracti128_si256': 2,
           '_mm256_insertf128_ps': 2, '_mm256_insertf128_si256': 2, '_mm_extract_epi8': 16}
IMM_TEST = {'_mm256_cmp_ps': list(range(32)), '_mm_extract_epi8': list(range(16)),
            '_mm_shuffle_epi32': [0, 1, 2, 3, 27, 57, 64, 78, 100, 177, 192, 228, 255]}
IMM_SHIFT = [0, 1, 7, 8, 15, 16, 31, 32, 33, 63, 64, 127, 255]


# ================================================================ v1.7.0 additions (appended; nothing above is changed)
# register types __m256d / __m128d: same 32-bit-cell model (8 / 4 words = 4 / 2 doubles, little endian).
# undefined-bits constructors without operands (no observable result, so no differential observations):
UNDEF = {'_mm_undefined_ps': 'm128', '_mm_undefined_si128': 'm128i', '_mm256_undefined_pd': 'm256d'}
# --- SSE2 / SSSE3 integer interleave and byte operations (w36, w39)
def _ob8(B):
    return ('agen 4 (fun j => let ob := fun t => bsel (if t mod 2 =? 0 then X0 else X1) (t / 2 + %d) in '
            'pk4 (ob (4 * j)) (ob (4 * j + 1)) (ob (4 * j + 2)) (ob (4 * j + 3)))' % B)
def _oh16(B):
    return ('agen 4 (fun j => let oh := fun t => hsel (if t mod 2 =? 0 then X0 else X1) (t / 2 + %d) in '
            'pk2 (oh (2 * j)) (oh (2 * j + 1)))' % B)
op('_mm_unpacklo_epi8', 'm128i', ['m128i', 'm128i'], _ob8(0))
op('_mm_unpackhi_epi8', 'm128i', ['m128i', 'm128i'], _ob8(8))
op('_mm_unpacklo_epi16', 'm128i', ['m128i', 'm128i'], _oh16(0))
op('_mm_unpackhi_epi16', 'm128i', ['m128i', 'm128i'], _oh16(4))
op('_mm_unpacklo_epi32', 'm128i', ['m128i', 'm128i'], 'agen 4 (fun j => Znth (j / 2) (if j mod 2 =? 0 then X0 else X1) 0)')
op('_mm_unpackhi_epi32', 'm128i', ['m128i', 'm128i'], 'agen 4 (fun j => Znth (2 + j / 2) (if j mod 2 =? 0 then X0 else X1) 0)')
op('_mm_unpacklo_epi64', 'm128i', ['m128i', 'm128i'], 'agen 4 (fun j => if j <? 2 then Znth j X0 0 else Znth (j - 2) X1 0)')
op('_mm_undefined_si128', 'm128i', [], 'agen 0 (fun j => j)', 'ex')
op('_mm_or_si128', 'm128i', ['m128i', 'm128i'], 'lw2 4 l_or X0 X1')
op('_mm_extract_epi16', 'int', ['m128i', 'imm'], 'half (Znth ((I mod 8) / 2) X0 0) (I mod 2)')
op('_mm_bsrli_si128', 'm128i', ['m128i', 'imm'],
   'agen 4 (fun j => let ob := fun t => if t + I <? 16 then bsel X0 (t + I) else 0 in pk4 (ob (4 * j)) (ob (4 * j + 1)) (ob (4 * j + 2)) (ob (4 * j + 3)))')
op('_mm_cvtsi32_si128', 'm128i', ['int'], 'agen 4 (fun j => if j =? 0 then u32 I else 0)')
op('_mm_set1_epi32', 'm128i', ['int'], 'agen 4 (fun _ => u32 I)')
op('_mm_set1_ps', 'm128', ['float'], 'agen 4 (fun _ => bits32 I)')
op('_mm_min_ps', 'm128', ['m128', 'm128'], 'lw2 4 l_min_ps X0 X1')
op('_mm_packus_epi16', 'm128i', ['m128i', 'm128i'],
   'agen 4 (fun j => let pb := fun k => sat_u8 (s16 (half (Znth ((k mod 8) / 2) (if k <? 8 then X0 else X1) 0) ((k mod 8) mod 2))) in '
   'pk4 (pb (4 * j)) (pb (4 * j + 1)) (pb (4 * j + 2)) (pb (4 * j + 3)))')
op('_mm256_cvtepu8_epi32', 'm256i', ['m128i'], 'agen 8 (fun j => byte (Znth (j / 4) X0 0) (j mod 4))')
# --- AVX / AVX2 (w36 x64 transpose: pd family; w37 x8-packw: 256-bit si256 forms)
_unp = 'agen 8 (fun j => let q := j / 4 in let w := j mod 4 in Znth (4 * q + %s(w mod 2)) (if w <? 2 then X0 else X1) 0)'
op('_mm256_unpacklo_pd', 'm256d', ['m256d', 'm256d'], _unp % '')
op('_mm256_unpackhi_pd', 'm256d', ['m256d', 'm256d'], _unp % '2 + ')
op('_mm256_unpacklo_epi64', 'm256i', ['m256i', 'm256i'], _unp % '')
op('_mm256_unpackhi_epi64', 'm256i', ['m256i', 'm256i'], _unp % '2 + ')
op('_mm256_insertf128_pd', 'm256d', ['m256d', 'm128d', 'imm'], 'agen 8 (fun j => if j / 4 =? I mod 2 then Znth (j mod 4) X1 0 else Znth j X0 0)')
op('_mm256_extractf128_pd', 'm128d', ['m256d', 'imm'], 'agen 4 (fun j => Znth (4 * (I mod 2) + j) X0 0)')
op('_mm256_castpd256_pd128', 'm128d', ['m256d'], 'agen 4 (fun j => Znth j X0 0)')
op('_mm256_undefined_pd', 'm256d', [], 'agen 0 (fun j => j)', 'ex')
_p2 = ('agen 8 (fun j => let c := (I / 16 ^ (j / 4)) mod 16 in if 8 <=? c then 0 else '
       'Znth (4 * (c mod 2) + j mod 4) (if c mod 4 <? 2 then X0 else X1) 0)')
op('_mm256_permute2f128_pd', 'm256d', ['m256d', 'm256d', 'imm'], _p2)
op('_mm256_permute2f128_si256', 'm256i', ['m256i', 'm256i', 'imm'], _p2)
op('_mm256_set1_epi64x', 'm256i', ['ll'], 'agen 8 (fun j => if j mod 2 =? 0 then I mod M32 else (I / M32) mod M32)')
op('_mm256_blend_epi32', 'm256i', ['m256i', 'm256i', 'imm'], 'agen 8 (fun j => if Z.testbit I j then Znth j X1 0 else Znth j X0 0)')

IMM_MAX.update({'_mm_extract_epi16': 8, '_mm256_insertf128_pd': 2, '_mm256_extractf128_pd': 2})
IMM_TEST.update({'_mm_extract_epi16': list(range(8)), '_mm_bsrli_si128': list(range(18)) + [31, 100, 255],
                 '_mm256_permute2f128_pd': list(range(256)), '_mm256_permute2f128_si256': list(range(256)),
                 '_mm256_blend_epi32': list(range(256))})
# per-op cap on the number of random cases (for the ops that are exhaustive over a 256-value immediate)
NCAP = {'_mm256_permute2f128_pd': 6, '_mm256_permute2f128_si256': 6, '_mm256_blend_epi32': 6}


def imm_values(cname):
    if cname in IMM_TEST:
        return IMM_TEST[cname]
    if cname in IMM_MAX:
        return list(range(IMM_MAX[cname]))
    return IMM_SHIFT
