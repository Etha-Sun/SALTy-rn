void shadow_given(void)
/*@ Require emp Ensure emp */
{
  int x = 0;
  /*@ Assert exists (Outer:Z), Outer==&x && undef_data_at(Outer,int) */
  /*@ Given Outer */
  /*@ Inv Assert Outer==&x && 0<=k && k<=1 && undef_data_at(Outer,int) */
  for (unsigned long long k=1;k>0;k=0) {
    int x=1;
    /*@ Assert x==1 && k==1 && undef_data_at(Outer,int) */
  }
}
