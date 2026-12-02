#include "model.h"
/*@ Import Coq Require Import KernelNeon */
/*@ Extern Coq
 (neon_tail8 : Z -> Z) (neon_tail4 : Z -> Z) (neon_tail2 : Z -> Z)
 (one_z : Z -> list Z) (one_f : fp32 -> list fp32)
 (neon_acc_group : Z -> Z -> panel -> Z -> list Z -> list Z) */
