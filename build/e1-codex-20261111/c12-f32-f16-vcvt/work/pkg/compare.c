/* Executed by both the QCP wrapper and the C/QEMU differential harness. */
int compare_outputs(const unsigned short* a, const unsigned short* b, size_t n)
/*@ With (L : list Z)
 Require sizeof(unsigned short)==2 && 0<=n && n<=9223372036854775807 &&
  0<=(size_t)a && (size_t)a+2*n<=(2*9223372036854775807+2) &&
  0<=(size_t)b && (size_t)b+2*n<=(2*9223372036854775807+2) &&
  UShortArray::full(a,n,L) * UShortArray::full(b,n,L)
 Ensure __return==1 && UShortArray::full(a@pre,n@pre,L) * UShortArray::full(b@pre,n@pre,L) */
{
 size_t i=0;
 /*@ Inv Assert sizeof(unsigned short)==2 && 0<=i && i<=n && n==n@pre && a==a@pre && b==b@pre &&
  n<=9223372036854775807 &&
  0<=(size_t)a && (size_t)a+2*n<=(2*9223372036854775807+2) &&
  0<=(size_t)b && (size_t)b+2*n<=(2*9223372036854775807+2) &&
  UShortArray::full(a,n,L) * UShortArray::full(b,n,L) */
 for (;i<n;i++) { if(a[i]!=b[i]) return 0; }
 return 1;
}
