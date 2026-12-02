#include "../model.h"

/* assert(c): the verified kernel must establish every assert condition */
void qcp_assert(int condition)
/*@ Require condition != 0 && emp
    Ensure emp */
{
}
