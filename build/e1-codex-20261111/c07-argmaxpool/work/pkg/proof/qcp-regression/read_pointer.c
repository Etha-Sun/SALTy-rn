/*@ Extern Coq (PtrArray::full : Z -> Z -> list Z -> Assertion) (Znth : {A} -> Z -> list A -> A -> A) */
/*@ include strategies "ptr_array.strategies" */
const float* read_first(const float** input)
/*@ With (n : Z) (P : list Z)
    Require 1 <= n && PtrArray::full(input, n, P)
    Ensure __return == Znth(0, P, 0) && PtrArray::full(input@pre, n, P) */
{ return *input; }
