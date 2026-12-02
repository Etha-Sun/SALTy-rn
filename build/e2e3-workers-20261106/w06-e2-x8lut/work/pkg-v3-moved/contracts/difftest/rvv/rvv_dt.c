/* Instruction-level differential test of contracts/rvv.h against real RVV intrinsics (QEMU, VLEN 128/256/512).
 * Input (stdin): lines "C <avl> <seed>" are generated internally; this program is self-contained:
 *   for each case: random table TB[256], random index vector X[VLMAX], vl chosen by vsetvl from avl.
 * Output: one line per case with avl, vl and hex dumps, consumed by rvv_dt_check.py (which evaluates the Coq
 * definitions on the same data):
 *   V <avl> <vl>                      vsetvl result (checked against vsetvl_rel in Coq)
 *   G <vl> <TB hex> <X hex vl lanes> <gather result hex vl lanes>
 *   L <vl> <mem hex> <loaded lanes hex>      vle8: lanes < vl equal memory
 *   S <vl> <vec hex> <stored bytes hex>      vse8: bytes < vl equal vector lanes, bytes >= vl untouched (0xAA)
 */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t st = 0x9E3779B97F4A7C15ull;
static uint8_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return (uint8_t)(st >> 24); }
static void hex(const uint8_t *p, size_t n) { for (size_t i = 0; i < n; i++) printf("%02x", p[i]); }

int main(void) {
  size_t vlmax = __riscv_vsetvlmax_e8m8();
  printf("VLMAX %zu\n", vlmax);
  static uint8_t TB[256], X[1024], R[1024], M[1024], O[1024];
  size_t avls[] = {1, 2, 3, 7, 15, 16, 17, 31, 63, 64, 65, 100, 127, 128, 129, 200, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 5000};
  for (int rep = 0; rep < 8; rep++) {
    for (size_t a = 0; a < sizeof avls / sizeof avls[0]; a++) {
      size_t avl = avls[a] + (rep > 4 ? rnd() % 5 : 0);
      for (int i = 0; i < 256; i++) TB[i] = rep == 0 ? (uint8_t)i : rnd();
      for (size_t i = 0; i < vlmax; i++) X[i] = rep == 1 ? (uint8_t)i : rnd();
      for (size_t i = 0; i < vlmax; i++) M[i] = rnd();
      size_t vl = __riscv_vsetvl_e8m8(avl);
      printf("V %zu %zu\n", avl, vl);
      vuint8m8_t vx = __riscv_vle8_v_u8m8(X, vlmax);
      vuint8m8_t vy = __riscv_vluxei8_v_u8m8(TB, vx, vl);
      __riscv_vse8_v_u8m8(R, vy, vl);
      printf("G %zu ", vl); hex(TB, 256); printf(" "); hex(X, vl); printf(" "); hex(R, vl); printf("\n");
      vuint8m8_t vm = __riscv_vle8_v_u8m8(M, vl);
      __riscv_vse8_v_u8m8(R, vm, vlmax);
      printf("L %zu ", vl); hex(M, vl); printf(" "); hex(R, vl); printf("\n");
      memset(O, 0xAA, sizeof O);
      vuint8m8_t vs = __riscv_vle8_v_u8m8(M, vlmax);
      __riscv_vse8_v_u8m8(O, vs, vl);
      printf("S %zu ", vl); hex(M, vlmax); printf(" "); hex(O, vlmax); printf("\n");
    }
  }
  return 0;
}
