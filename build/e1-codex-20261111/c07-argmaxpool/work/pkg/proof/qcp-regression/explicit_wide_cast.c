long long explicit_wide_cast(unsigned long long x)
/*@ Require 1 <= x && x <= 2147483649 && emp
    Ensure __return == x@pre && emp */
{ return (long long) x; }
