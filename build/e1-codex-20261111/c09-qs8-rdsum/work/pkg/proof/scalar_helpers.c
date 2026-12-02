typedef unsigned long long size_t;
/* Executable tokens copied from XNNPACK src/xnnpack/math.h:49-59,
   with the XNN_UNPREDICTABLE branch hint expanded to the condition. */
size_t min(size_t a, size_t b)
/*@ Require emp Ensure __return <= a@pre && __return <= b@pre && (__return == a@pre || __return == b@pre) && emp */
{ return (b < a) ? b : a; }
size_t doz(size_t a, size_t b)
/*@ Require emp Ensure ((b@pre < a@pre && __return == a@pre-b@pre) || (a@pre <= b@pre && __return == 0)) && emp */
{ return (b < a) ? a-b : 0; }
