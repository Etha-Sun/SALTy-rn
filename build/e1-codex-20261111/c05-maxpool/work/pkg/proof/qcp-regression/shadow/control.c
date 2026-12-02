void shadow_control(void)
/*@ Require emp Ensure emp */
{
  int x=0;
  /*@ Inv Assert 0<=k && k<=1 && undef_data_at(&x,int) */
  for (unsigned long long k=1;k>0;k=0) {
    int x=1;
  }
}
