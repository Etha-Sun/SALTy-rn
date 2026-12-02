/* Common bitwise value/index and option-cell frame contract of both repaired kernels.
 * The full-body VC providers are generated separately by proof/check.py. */
#include "contracts/neon/neon_contracts.h"
#include "proof/main/neon/model.h"
void argmaxpool_spec(
    size_t output_pixels,
    size_t pooling_elements,
    size_t channels,
    const float** input,
    size_t input_offset,
    size_t input_pixel_stride,
    float* output,
    uint32_t* index,
    size_t input_increment,
    size_t output_increment,
    size_t index_increment)
/*@ With (E : PoolEnv) Require pool_valid(E) && 0<output_pixels && 0<pooling_elements && 0<channels && output_pixels==env_pixels(E) && pooling_elements==env_rows(E) && channels==env_channels(E) && input==env_input(E) && input_offset==env_offset(E) && input_pixel_stride==env_stride(E) && output==env_output(E) && index==env_index(E) && input_increment==env_input_inc(E) && output_increment==env_output_inc(E) && index_increment==env_index_inc(E) && FloatArray::mixed_full(env_fbase(E),Zlength(env_F(E)),env_F(E)) * PtrArray::full(env_pbase(E),Zlength(env_P(E)),env_P(E)) * FloatArray::mixed_full(env_obase(E),Zlength(env_O(E)),env_O(E)) * UIntArray::mixed_full(env_ibase(E),Zlength(env_I(E)),env_I(E)) Ensure FloatArray::mixed_full(env_fbase(E),Zlength(env_F(E)),env_F(E)) * PtrArray::full(env_pbase(E),Zlength(env_P(E)),env_P(E)) * FloatArray::mixed_full(env_obase(E),Zlength(env_O(E)),completed_output(E,env_pixels(E))) * UIntArray::mixed_full(env_ibase(E),Zlength(env_I(E)),completed_index(E,env_pixels(E))) */
;
