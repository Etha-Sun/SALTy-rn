#ifndef VEKTO_SHIM_ASSERT_H
#define VEKTO_SHIM_ASSERT_H
void qcp_assert(int condition);
#define assert(x) qcp_assert(x)
#endif
