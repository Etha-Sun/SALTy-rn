/* Tool regression only; not a kernel specification or domain restriction. */
void probe(int n, int *out)
/*@ Require 0 < n && n < 100 && store(out, int, 0)
    Ensure store(out@pre, int, n@pre) */
{
  int s = 0;
  do {
    /*@ Inv 0 <= i && i <= 1 && 0 <= s && s < n && n == n@pre && out == out@pre && store(out, int, 0) */
    for (int i = 0; i < 1; i++) {
    }
    s += 1;
  }
  /*@ Inv 0 < s && s <= n && n == n@pre && out == out@pre && store(out, int, 0) */
  while (s < n);
  if (n > 0) {
    *out = s;
  }
}
