#ifndef VEKTO_LIB_HVX_TYPES_H
#define VEKTO_LIB_HVX_TYPES_H
/* Vekto unified HVX library: register types (Hexagon HVX, 128-byte vector mode: __HVX_ARCH__ >= 66, __HVX_LENGTH__ 128).
   Supervisor ruling 1: a register cell is an unsigned same-width lane; the value is the bit pattern.
   HVX_Vector = 128 byte lanes, HVX_VectorPair = 256 byte lanes (low vector first).  The packages include this file;
   they do not write their own typedefs. */
typedef unsigned long long size_t;
typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef struct HVX_Vector { unsigned char s[128]; } HVX_Vector;
typedef struct HVX_VectorPair { unsigned char s[256]; } HVX_VectorPair;
#ifndef NULL
#define NULL 0
#endif
#endif
