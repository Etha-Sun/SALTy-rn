/* Extracted scalar conversion used by both V-005 current_batch initializers. */
typedef unsigned long long size_t;
size_t min(size_t a, size_t b)
/*@ Require emp Ensure __return <= a@pre && __return <= b@pre && emp */
{
  return b < a ? b : a;
}
int batch(size_t r)
/*@ Require emp Ensure 0 <= __return && __return <= 252 && emp */
{
  int current_batch = min(r, 252);
  return current_batch;
}
