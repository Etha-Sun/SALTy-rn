/* Execute exactly the comparator body proved in the generated spec unit. */
#include COMPARATOR_FILE
static uint8_t lhs[256], rhs[256];
int main(void) {
  for(unsigned n=1;n<=256;n++) {
    for(unsigned i=0;i<n;i++) lhs[i]=rhs[i]=(uint8_t)(17*i+n);
    if(compare_outputs(n,lhs,rhs)!=1) return 10;
    unsigned positions[3]={0,n/2,n-1};
    for(unsigned k=0;k<3;k++) {
      unsigned j=positions[k];rhs[j]^=1;
      if(compare_outputs(n,lhs,rhs)!=0) return 20+(int)k;
      rhs[j]^=1;
    }
  }
  return 0;
}
