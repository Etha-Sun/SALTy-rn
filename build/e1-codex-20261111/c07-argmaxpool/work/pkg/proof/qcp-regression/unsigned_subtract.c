unsigned long long unsigned_subtract(unsigned long long x)
/*@ Require 1 <= x && x <= 2147483649 && emp
    Ensure __return == x@pre - 1 && emp */
{ return x - 1; }
