/* Serialize identical XNNPACK parameter bytes into each source's declared type. */
#include "../spec/compare.c"
int main(void) {
  const size_t lengths[] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257,511,512,513,1023,1024,1025,1537};
  const uint32_t bounds[][2] = {{0,255},{20,200},{0,0},{128,128},{1,254},{254,255},{0,1},{1,0},{255,0},{200,20},{10,9},{0,200},{20,255}};
  uint8_t input[1552], output[1552], probe[1552];
  for (size_t k=0;k<sizeof(lengths)/sizeof(lengths[0]);++k)
  for (size_t b=0;b<sizeof(bounds)/sizeof(bounds[0]);++b)
  for (size_t pattern=0;pattern<4;++pattern) {
    struct xnn_u8_minmax_params params;
    memcpy(&params,bounds[b],sizeof(params));
    const size_t n=lengths[k];
    for (size_t i=0;i<sizeof(input);++i)
      input[i]=(uint8_t)(pattern==0?100:pattern==1?i:pattern==2?i*73+19:255-i%256);
    memset(output,0xA5,sizeof(output));
    KERNEL(n,input,output,&params);
    memcpy(probe,output,n);
    if (c30_same(n,output,probe)!=1) return 6;
    probe[0]^=1;
    if (c30_same(n,output,probe)!=0) return 7;
    for (size_t i=n;i<sizeof(output);++i) if (output[i]!=0xA5) return 4;
    if (fwrite(output,1,n,stdout)!=n) return 5;
  }
  return 0;
}
