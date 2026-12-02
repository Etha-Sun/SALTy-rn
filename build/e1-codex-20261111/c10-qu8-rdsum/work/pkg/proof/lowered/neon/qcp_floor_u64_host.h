/* Generated host implementation; QCP contracts come from the common library. */
#ifndef QCP_FLOOR_U64_HOST_H
#define QCP_FLOOR_U64_HOST_H
#include <math.h>
unsigned long long (qcp_floor_u64)(unsigned long long x);
#define qcp_floor_u64(x) ((unsigned long long)floor((double)(x)))
#endif
