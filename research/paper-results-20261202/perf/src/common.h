#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
static uint32_t rs=12345; static inline uint32_t rnd(void){ rs=rs*1103515245u+12345u; return rs>>8; }
static uint32_t fnv(const void*p,size_t n){ const uint8_t*b=p; uint32_t h=2166136261u; for(size_t i=0;i<n;i++){h^=b[i];h*=16777619u;} return h; }
