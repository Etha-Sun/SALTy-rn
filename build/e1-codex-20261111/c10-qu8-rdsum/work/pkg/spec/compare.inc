int rdsum_equal_u32(size_t n,const uint32_t *left,const uint32_t *right)
/*@ With (L:list Z)
 Require 0<=n && n<=4611686018427387903 && UIntArray::full(left,n,L) * UIntArray::full(right,n,L)
 Ensure __return==1 && UIntArray::full(left,n,L) * UIntArray::full(right,n,L) */
{
 size_t i=0;
 /*@ Inv n==n@pre && left==left@pre && right==right@pre && 0<=i && i<=n && n<=4611686018427387903 && UIntArray::full(left,n,L) * UIntArray::full(right,n,L) */
 while(i<n){
  uint32_t x=left[i];
  uint32_t y=right[i];
  if(x!=y)return 0;
  i++;
 }
 return 1;
}
