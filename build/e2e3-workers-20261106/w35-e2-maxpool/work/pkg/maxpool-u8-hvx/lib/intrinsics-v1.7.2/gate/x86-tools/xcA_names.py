W06 = "mm256_xor_si256 mm_xor_si128 mm_extract_epi8 mm_srli_epi32 mm_srli_epi64 mm256_shuffle_epi8 mm_shuffle_epi8 mm256_sub_epi8 mm256_subs_epi8 mm_sub_epi8 mm_subs_epi8 mm_storel_epi64 mm_storeu_si16 mm_storeu_si32".split()
W12 = "mm_cvtsi128_si32_avx_s8_h mm_cvtsi128_si32_avx_u8_h mm_srli_epi32_avx_s8_h mm_srli_epi32_avx_u8_h mm_srli_epi64_avx_s8_h mm_srli_epi64_avx_u8_h".split()
W07 = "mm_srli_epi32 mm_srli_epi64 mm_extract_epi8 mm_storeu_si16 mm_storeu_si32 mm_storeu_si64 mm_packs_epi16 mm256_cvtepi8_epi32".split()
NAMES = ['xc_W06_' + x for x in W06] + ['xc_W12_' + x for x in W12] + ['xc_W07_' + x for x in W07]
if __name__ == '__main__':
    print(' '.join(NAMES))
