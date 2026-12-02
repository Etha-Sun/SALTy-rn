#ifndef VEKTO_SHIM_ASSERT_H
#define VEKTO_SHIM_ASSERT_H
/* assert(c) is a proof obligation: the condition must hold on every path (same model as the RVV unit; QCP crashes near do-while). */
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
#define assert(x) qcp_assert(x)
#endif
