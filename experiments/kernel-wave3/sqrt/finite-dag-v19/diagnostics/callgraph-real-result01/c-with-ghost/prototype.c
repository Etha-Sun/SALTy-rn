#include "source/unit.c"
/* Nonrecursive implementation summary prototype; no claim of complete sqrt IEEE correctness. */
 
 

 
void proof_dag_compare(uint32_t u,double y,float x) {}

 
void proof_dag_box_input(float x,float y) {}

 
void proof_dag_two_congruence(float x,float y,uint32_t lo,uint32_t hi) {
  if(x==x) proof_dag_box_input(x,y);
}

 

 
void proof_dag_half_width(uint32_t lo,uint32_t hi,uint32_t mid) {}

struct dag_interval { uint32_t lo,hi; };
 
struct dag_interval dag_step_native(float x,uint32_t lo,uint32_t hi) {
  if(hi-lo>1) {
    uint32_t mid=(lo+hi)/2;
    proof_dag_half_width(lo,hi,mid);
    double y=(double)bits_float(mid);
    proof_dag_compare(mid,y,x);
    if(y*y<=(double)x) lo=mid; else hi=mid;
  }
  struct dag_interval result={lo,hi};
  return result;
}
 
struct dag_interval dag_two_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_step_native(x,lo,hi);
  struct dag_interval b=dag_step_native(x,a.lo,a.hi);
  return b;
}
 
int dag_two_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_two_native(x,lo,hi);
  struct dag_interval b=dag_two_native(y,lo,hi);
  proof_dag_two_congruence(x,y,lo,hi);
  return a.lo==b.lo && a.hi==b.hi;
}
 
struct dag_interval dag_four_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_step_native(x,lo,hi);
  struct dag_interval b=dag_step_native(x,a.lo,a.hi);
  struct dag_interval c=dag_step_native(x,b.lo,b.hi);
  struct dag_interval d=dag_step_native(x,c.lo,c.hi);
  return d;
}

 
void proof_dag_four_congruence(float x,float y,uint32_t lo,uint32_t hi) {
  if(x==x) proof_dag_box_input(x,y);
}

 
int dag_four_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_four_native(x,lo,hi);
  struct dag_interval b=dag_four_native(y,lo,hi);
  proof_dag_four_congruence(x,y,lo,hi);
  return a.lo==b.lo && a.hi==b.hi;
}
 
struct dag_interval dag_eight_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_four_native(x,lo,hi);
  struct dag_interval b=dag_four_native(x,a.lo,a.hi);
  return b;
}

 
void proof_dag_eight_congruence(float x,float y,uint32_t lo,uint32_t hi) {
  if(x==x) proof_dag_box_input(x,y);
}

 
int dag_eight_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_eight_native(x,lo,hi);
  struct dag_interval b=dag_eight_native(y,lo,hi);
  proof_dag_eight_congruence(x,y,lo,hi);
  return a.lo==b.lo && a.hi==b.hi;
}
 
struct dag_interval dag_sixteen_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_eight_native(x,lo,hi);
  struct dag_interval b=dag_eight_native(x,a.lo,a.hi);
  return b;
}

 
void proof_dag_eight_universal(float x,float y) {
  if(x==x) proof_dag_box_input(x,y);
}


 
void proof_dag_sixteen_congruence(float x,float y,uint32_t lo,uint32_t hi) {
  proof_dag_eight_universal(x,y);
  if(x==x) proof_dag_box_input(x,y);
}

 
int dag_sixteen_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_sixteen_native(x,lo,hi);
  struct dag_interval b=dag_sixteen_native(y,lo,hi);
  proof_dag_sixteen_congruence(x,y,lo,hi);
  return a.lo==b.lo && a.hi==b.hi;
}
 
struct dag_interval dag_thirtyone_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_sixteen_native(x,lo,hi);
  struct dag_interval b=dag_eight_native(x,a.lo,a.hi);
  struct dag_interval c=dag_four_native(x,b.lo,b.hi);
  struct dag_interval d=dag_two_native(x,c.lo,c.hi);
  struct dag_interval e=dag_step_native(x,d.lo,d.hi);
  return e;
}

 
void proof_dag31_result(float x,float y,uint32_t lo,uint32_t hi,
                        uint32_t ax,uint32_t ah,uint32_t bx,uint32_t bh) {
  if(x==x) {
    proof_dag_box_input(x,y);
     
     
  } else {
     
  }
}

 
int dag_thirtyone_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_thirtyone_native(x,lo,hi);
  struct dag_interval b=dag_thirtyone_native(y,lo,hi);
  proof_dag31_result(x,y,lo,hi,a.lo,a.hi,b.lo,b.hi);
  return a.lo==b.lo && a.hi==b.hi;
}
 

 
void proof_dag_capacity_step(uint32_t k) {}

 
uint32_t dag_width31(uint32_t d) {
   
  for(uint32_t k=0;k<31;k++) {
    proof_dag_capacity_step(k);
    if(d>1) d=(d+1)/2;
  }
  return d;
}

 

 

 

 

 
