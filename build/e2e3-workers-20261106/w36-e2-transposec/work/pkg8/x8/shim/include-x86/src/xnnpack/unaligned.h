#ifndef VEKTO_SHIM_XNN_UNALIGNED_H
#define VEKTO_SHIM_XNN_UNALIGNED_H
#include <stdint.h>
/* Declarations only; the contracts are in the shared common contract library (VEKTO_COMMON_BYTES_UCHAR). */
void unaligned_store_u16(void* address, uint16_t value);
void unaligned_store_u32(void* address, uint32_t value);
#endif
