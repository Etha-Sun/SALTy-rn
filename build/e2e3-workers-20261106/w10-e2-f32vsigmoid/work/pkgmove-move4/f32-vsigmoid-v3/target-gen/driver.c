// Differential-test driver: runs xnn_f32_vsigmoid_ukernel__<variant> over many (length, offset) windows
// of an input file and writes all outputs (raw float bits) to an output file.
// Each call gets an exactly-sized heap copy of its input (so out-of-bounds reads fault under ASAN/guard)
// and an output buffer with canaries on both sides (checked after the call).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct xnn_f32_default_params { char unused; };

#ifndef KERNEL
#error "define KERNEL"
#endif
void KERNEL(size_t batch, const float* input, float* output, const struct xnn_f32_default_params* restrict params);

#define GUARD 16
static const uint32_t CANARY = 0xDEADBEEFu;

int main(int argc, char** argv) {
  if (argc != 3) { fprintf(stderr, "usage: %s in.bin out.bin\n", argv[0]); return 2; }
  FILE* f = fopen(argv[1], "rb");
  if (!f) { perror("in"); return 2; }
  fseek(f, 0, SEEK_END);
  long bytes = ftell(f);
  fseek(f, 0, SEEK_SET);
  size_t N = (size_t) bytes / 4;
  float* all = malloc(bytes);
  if (fread(all, 1, bytes, f) != (size_t) bytes) { perror("read"); return 2; }
  fclose(f);
  FILE* o = fopen(argv[2], "wb");
  if (!o) { perror("out"); return 2; }

  static const size_t lens[] = {
    1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
    41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,
    80,95,96,97,111,112,113,127,128,129,130,191,192,193,255,256,257,383,384,385,511,512,513,1000,1023,1024,1025,2049};
  static const size_t offs[] = {0, 5, 37, 211};
  size_t calls = 0;
  for (size_t li = 0; li < sizeof(lens) / sizeof(lens[0]); li++) {
    for (size_t oi = 0; oi < sizeof(offs) / sizeof(offs[0]); oi++) {
      size_t L = lens[li], off = offs[oi];
      if (off + L > N) continue;
      float* in = malloc(L * 4);
      memcpy(in, all + off, L * 4);
      uint32_t* ob = malloc((L + 2 * GUARD) * 4);
      for (size_t i = 0; i < L + 2 * GUARD; i++) ob[i] = CANARY;
      KERNEL(L * sizeof(float), in, (float*) (ob + GUARD), NULL);
      for (size_t i = 0; i < GUARD; i++) {
        if (ob[i] != CANARY || ob[GUARD + L + i] != CANARY) {
          fprintf(stderr, "canary corrupted: L=%zu off=%zu\n", L, off);
          return 3;
        }
      }
      fwrite(ob + GUARD, 4, L, o);
      free(in);
      free(ob);
      calls++;
    }
  }
  fclose(o);
  fprintf(stderr, "calls=%zu\n", calls);
  return 0;
}
