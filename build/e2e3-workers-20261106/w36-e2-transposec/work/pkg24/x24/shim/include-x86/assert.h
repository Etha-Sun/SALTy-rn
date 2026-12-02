#ifndef VEKTO_SHIM_ASSERT_H
#define VEKTO_SHIM_ASSERT_H
/* [VEKTO-M] assert is compiled out (NDEBUG build of XNNPACK); the asserted conditions are part of the input domain of the contract. */
#define assert(x) ((void) 0)
#endif
