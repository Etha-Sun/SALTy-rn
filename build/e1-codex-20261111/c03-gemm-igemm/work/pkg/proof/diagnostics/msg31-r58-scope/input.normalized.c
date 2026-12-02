void merge_scope_probe(int n,int *p)

{ int i=n;
while (1) {

*p=*p+1;
i=i-1;
  if (!(i!=0)) break;  /* R58: moved from the do-while condition */
}
}
