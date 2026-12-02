/* Public observation: the frozen kernels add the same mathematical signed-byte sum to Init.
 * [VEKTO-C-004] n <= 2^24 and order-independent signed32 bounds.
 * [VEKTO-C-018] the input and output resources are disjoint.
 * NEON requires up to 15 extra readable bytes, represented by arbitrary signed-byte cells.
 */
/*@ With (L:list Z) (Init:Z)
Require input>0 && output>0 && params>0 && 0<batch && batch<=16777216 && rs_c004(batch,Init) && CharArray::full(input,batch+15,L) * data_at(output,int,Init)
Ensure CharArray::full(input@pre,batch@pre+15,L) * data_at(output@pre,int,Init+rs_prefix(L,batch@pre)) */
