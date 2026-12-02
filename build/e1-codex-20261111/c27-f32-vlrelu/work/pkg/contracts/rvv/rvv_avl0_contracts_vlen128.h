/* Include AFTER rvv_contracts_vlen128.h; call with where(avl0) vf = vf. */
/*@ Extern Coq (vsl0_ok : Z -> (Z -> Z) -> Prop) */
size_t __riscv_vsetvl_e8m2(size_t avl)
/*@ avl0 With (vf : Z -> Z)
    Require 0 <= avl && vsl0_ok(32, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl0_ok(32, vf) &&
      0 <= __return && __return <= avl@pre && __return <= 32 && emp */;
