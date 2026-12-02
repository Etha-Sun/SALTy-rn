/* Diagnostic only: the actual A_fixed wide signed conversion under the
 * strongest existing pointer-table cardinality bound. No kernel rewriting. */
typedef unsigned long long size_t;
typedef long long ptrdiff_t;
ptrdiff_t c031_signed_cast_probe(size_t kernel_elements)
/*@ Require 0<=kernel_elements && kernel_elements<=2305843009213693951 && emp
    Ensure __return==kernel_elements@pre-9 && emp */
{
  ptrdiff_t k = (ptrdiff_t) kernel_elements - 9;
  return k;
}
