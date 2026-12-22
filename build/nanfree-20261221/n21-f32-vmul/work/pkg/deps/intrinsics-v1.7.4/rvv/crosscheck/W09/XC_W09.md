# 交叉核对 W09（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W09.v

```
Cross-check W09 (f32-velu RVV contracts, contracts/rvv/Lanes.v, logical VektoRvvW09.Lanes) against the unified library RvvModel.v.
   Conventions of the correspondence:
   - W09 float lists hold fp32 values; a register FVec.full(p, n, L) is UIntArray.full(p, n, map bits_of_fp32 L), so a W09 float result
     list F corresponds to the library list `map bits32 F`;
   - W09 vint32m2/vbool lanes are signed (IntArray); the library cells are unsigned: signed list S <-> cell list map u32 S;
   - the "active lane" lists have length vl; hypotheses 0 <= vl <= Zlength(inputs) are the contracts' domain (vl <= N = Zlength of registers).
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W09_exist_nan_eq` | 证明相等 / 蕴含（在所述对应下） | `: forall (a b : fp32) (pa : Binary.is_nan 24 128 a = true) (pb : Binary.is_nan 24 128 b = true), a = b -> exist (fun x : fp32 => Binary.is_nan 24 128 x = true) ` |
| `xc_W09_rv_nan` | 证明相等 / 蕴含（在所述对应下） | `: W9.rv_nan = rv_nan.` |
| `xc_W09_lane_fadd` | 证明相等 / 蕴含（在所述对应下） | `: forall a b, bits32 (W9.rv_fadd a b) = rv_fadd (bits32 a) (bits32 b).` |
| `xc_W09_lane_fsub` | 证明相等 / 蕴含（在所述对应下） | `: forall a b, bits32 (W9.rv_fsub a b) = rv_fsub (bits32 a) (bits32 b).` |
| `xc_W09_lane_fmul` | 证明相等 / 蕴含（在所述对应下） | `: forall a b, bits32 (W9.rv_fmul a b) = rv_fmul (bits32 a) (bits32 b).` |
| `xc_W09_lane_ffma` | 证明相等 / 蕴含（在所述对应下） | `: forall a b c, bits32 (W9.rv_ffma a b c) = rv_ffma (bits32 a) (bits32 b) (bits32 c).` |
| `xc_W09_lane_ffms` | 证明相等 / 蕴含（在所述对应下） | `: forall a b c, bits32 (W9.rv_ffms a b c) = rv_ffms (bits32 a) (bits32 b) (bits32 c).` |
| `xc_W09_lane_flt` | 证明相等 / 蕴含（在所述对应下） | `: forall a b, W9.b2z (W9.rv_flt a b) = rv_flt (bits32 a) (bits32 b).` |
| `xc_W09_vfmul_vf` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl A, 0 <= vl <= Zlength A -> map bits32 (W9.vfmul_vf c vl A) = rv_vfmul_vf_list vl (map bits32 A) (bits32 c).` |
| `xc_W09_vfsub_vf` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl A, 0 <= vl <= Zlength A -> map bits32 (W9.vfsub_vf c vl A) = rv_vfsub_vf_list vl (map bits32 A) (bits32 c).` |
| `xc_W09_vfmul_vv` | 证明相等 / 蕴含（在所述对应下） | `: forall vl A B, 0 <= vl <= Zlength A -> vl <= Zlength B -> map bits32 (W9.vfmul_vv vl A B) = rv_vfmul_vv_list vl (map bits32 A) (map bits32 B).` |
| `xc_W09_vfmacc_vf` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl D A, 0 <= vl <= Zlength D -> vl <= Zlength A -> map bits32 (W9.vfmacc_vf c vl D A) = rv_vfmacc_vf_list vl (map bits32 D) (map bits32 A) (bits32 c)` |
| `xc_W09_vfmadd_vf` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl D A, 0 <= vl <= Zlength D -> vl <= Zlength A -> map bits32 (W9.vfmadd_vf c vl D A) = rv_vfmadd_vf_list vl (map bits32 D) (map bits32 A) (bits32 c)` |
| `xc_W09_vfmsub_vf` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl D A, 0 <= vl <= Zlength D -> vl <= Zlength A -> map bits32 (W9.vfmsub_vf c vl D A) = rv_vfmsub_vf_list vl (map bits32 D) (map bits32 A) (bits32 c)` |
| `xc_W09_vfmacc_vv` | 证明相等 / 蕴含（在所述对应下） | `: forall vl D A B, 0 <= vl <= Zlength D -> vl <= Zlength A -> vl <= Zlength B -> map bits32 (W9.vfmacc_vv vl D A B) = rv_vfmacc_vv_list vl (map bits32 D) (map b` |
| `xc_W09_vfmadd_vv` | 证明相等 / 蕴含（在所述对应下） | `: forall vl D A B, 0 <= vl <= Zlength D -> vl <= Zlength A -> vl <= Zlength B -> map bits32 (W9.vfmadd_vv vl D A B) = rv_vfmadd_vv_list vl (map bits32 D) (map b` |
| `xc_W09_vfmv_v_f` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl, 0 <= vl -> map bits32 (W9.vfmv_v_f c vl) = rv_vfmv_v_f_list vl (bits32 c).` |
| `xc_W09_vfslide1up_vf` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl A, 1 <= vl <= Zlength A -> map bits32 (W9.vfslide1up_vf c vl A) = rv_vfslide1up_vf_list vl (map bits32 A) (bits32 c).` |
| `xc_W09_vfslide1up_vl0` | 反例（vm_compute 证明两者不等，给出具体输入） | `: Zlength (W9.vfslide1up_vf fp32_zero 0 (repeat fp32_zero 8)) = 1 /\ Zlength (rv_vfslide1up_vf_list 0 (repeat 0 8) 0) = 0.` |
| `xc_W09_vmflt_vf` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl A, 0 <= vl <= Zlength A -> W9.vmflt_vf c vl A = rv_vmflt_vf_list vl (map bits32 A) (bits32 c).` |
| `xc_W09_vmslt_vx_i32` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl A, -2147483648 <= c < 2147483648 -> 0 <= vl <= Zlength A -> (forall j, 0 <= j < vl -> -2147483648 <= Znth j A 0 < 2147483648) -> W9.vmslt_vx_i32 c` |
| `xc_W09_vfmerge_vfm` | 证明相等 / 蕴含（在所述对应下） | `: forall c vl A M, 0 <= vl <= Zlength A -> vl <= Zlength M -> map bits32 (W9.vfmerge_vfm c vl A M) = rv_vfmerge_vfm_list vl (map bits32 A) (bits32 c) M.` |
| `xc_W09_vmerge_vvm` | 证明相等 / 蕴含（在所述对应下） | `: forall vl A B M, 0 <= vl <= Zlength A -> vl <= Zlength B -> vl <= Zlength M -> map bits32 (W9.vmerge_vvm vl A B M) = rv_vmerge_vvm_list vl (map bits32 A) (map` |
| `xc_W09_vreinterpret_f32_u32` | 证明相等 / 蕴含（在所述对应下） | `: forall A, W9.vreinterpret_f32_u32 A = rv_vreinterpret (map bits32 A).` |
| `xc_W09_vreinterpret_u32_f32` | 证明相等 / 蕴含（在所述对应下） | `: forall A, Forall (fun z => 0 <= z < 4294967296) A -> map bits32 (W9.vreinterpret_u32_f32 A) = rv_vreinterpret A.` |
| `xc_W09_vreinterpret_f32_i32` | 证明相等 / 蕴含（在所述对应下） | `: forall A, W9.vreinterpret_f32_i32 A = map s32 (rv_vreinterpret (map bits32 A)).` |
| `xc_W09_vadd_vv_u32` | 证明相等 / 蕴含（在所述对应下） | `: forall vl A B, 0 <= vl <= Zlength A -> vl <= Zlength B -> W9.vadd_vv_u32 vl A B = rv_vadd_vv_u32_list vl A B.` |
| `xc_W09_vand_vx_u32` | 证明相等 / 蕴含（在所述对应下） | `: forall m vl A, 0 <= m < 4294967296 -> 0 <= vl <= Zlength A -> W9.vand_vx_u32 m vl A = rv_vand_vx_u32_list vl A m.` |
| `xc_W09_vsll_vx_u32` | 证明相等 / 蕴含（在所述对应下） | `: forall sh vl A, 0 <= sh < 32 -> 0 <= vl <= Zlength A -> W9.vsll_vx_u32 sh vl A = rv_vsll_vx_u32_list vl A sh.` |
| `xc_W09_vsll_shift32` | 反例（vm_compute 证明两者不等，给出具体输入） | `: W9.vsll_vx_u32 32 1 [1] = [0] /\ rv_vsll_vx_u32_list 1 [1] 32 = [1].` |
| `xc_W09_vrgather_vv_f32` | 证明相等 / 蕴含（在所述对应下） | `: forall n vl A I, 0 <= vl <= Zlength I -> n <= Zlength A -> (forall j, 0 <= j < vl -> 0 <= Znth j I 0) -> map bits32 (W9.vrgather_vv_f32 n vl A I) = rv_vrgathe` |
| `xc_W09_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, W9.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |
| `xc_W09_vle_shape` | 证明相等 / 蕴含（在所述对应下） | `: forall (X : list fp32) vl, Zlength X = vl -> 0 <= vl -> rv_vle_f32_list vl X = map bits32 X.` |
| `xc_W09_vse_shape` | 证明相等 / 蕴含（在所述对应下） | `: forall (A : list fp32) vl, 0 <= vl <= Zlength A -> rv_vse_f32_list vl (map bits32 A) = sublist 0 vl A.` |
