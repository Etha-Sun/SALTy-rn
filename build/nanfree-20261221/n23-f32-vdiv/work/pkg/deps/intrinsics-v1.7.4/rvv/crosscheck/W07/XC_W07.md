# 交叉核对 W07（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W07.v

```
Cross-check W07 (qs8-vprelu, RVV side) <-> unified library lib/rvv/RvvModel.v.
   Package (verbatim copies under pkg/, logical name PreluSpec): contracts/rvv/RvvLanes.v (lane_*, *_rel, vse8_res, vsetvl_rel) and
   proof/bridge/PreluCore.v (rvv_fmax, rvv_fmin, wrap32, sat8, sat16).
   Correspondence of representations:
     package lanes are SIGNED Z (i8 -128..127, i16, i32; float32 = signed 32-bit pattern, lane_of_f x = wrap32 (bits32 x));
     library cells are UNSIGNED (u8/u16/u32).  Cell map: c32 = u32 (signed i32 / float lane -> cell), c16 = u16, c8 = u8.
     package relation  X_rel n A.. R  (lanes j < n of R equal lane_X (A j ..), the tail of R is unconstrained)
     <->  library  Znth j (rv_X_list n (map c A) ..) 0 = c (Znth j R 0)   for 0 <= j < n.
   Float scalars: package fp32 x <-> library bits32 x.
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W07_u32_wrap32` | 证明相等 / 蕴含（在所述对应下） | `: forall z, u32 (PR.wrap32 z) = u32 z.` |
| `xc_W07_wrap32_range` | 证明相等 / 蕴含（在所述对应下） | `: forall z, -2147483648 <= PR.wrap32 z < 2147483648.` |
| `xc_W07_u32_small` | 证明相等 / 蕴含（在所述对应下） | `: forall z, 0 <= z < 4294967296 -> u32 z = z.` |
| `xc_W07_s32_u32` | 证明相等 / 蕴含（在所述对应下） | `: forall a, -2147483648 <= a < 2147483648 -> s32 (u32 a) = a.` |
| `xc_W07_s16_u16` | 证明相等 / 蕴含（在所述对应下） | `: forall a, -32768 <= a < 32768 -> s16 (u16 a) = a.` |
| `xc_W07_s8_u8` | 证明相等 / 蕴含（在所述对应下） | `: forall a, -128 <= a < 128 -> s8 (u8 a) = a.` |
| `xc_W07_Znth_map0` | 证明相等 / 蕴含（在所述对应下） | `: forall (f : Z -> Z), f 0 = 0 -> forall j l, Znth j (map f l) 0 = f (Znth j l 0).` |
| `xc_W07_vmap1_Znth` | 证明相等 / 蕴含（在所述对应下） | `: forall (cell f : Z -> Z) n A j, cell 0 = 0 -> 0 <= j < n -> Znth j (vmap1 f n (map cell A)) 0 = f (cell (Znth j A 0)).` |
| `xc_W07_vmap2_Znth` | 证明相等 / 蕴含（在所述对应下） | `: forall (cell f : Z -> Z -> Z) n A B j, 0 <= j < n -> forall (c : Z -> Z), c 0 = 0 -> Znth j (vmap2 f n (map c A) (map c B)) 0 = f (c (Znth j A 0)) (c (Znth j ` |
| `xc_W07_f_of_lane` | 证明相等 / 蕴含（在所述对应下） | `: forall z, PL.f_of_lane z = of32 (u32 z).` |
| `xc_W07_lane_of_f` | 证明相等 / 蕴含（在所述对应下） | `: forall x, u32 (PL.lane_of_f x) = bits32 x.` |
| `xc_W07_lane_of_f_range` | 证明相等 / 蕴含（在所述对应下） | `: forall x, -2147483648 <= PL.lane_of_f x < 2147483648.` |
| `xc_W07_bits_f_of_lane` | 证明相等 / 蕴含（在所述对应下） | `: forall z, bits32 (PL.f_of_lane z) = u32 z.` |
| `xc_W07_vsext_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A R, 0 <= n -> (forall j, 0 <= j < n -> -128 <= Znth j A 0 < 128) -> PL.vsext_rel n A R -> forall j, 0 <= j < n -> Znth j (rv_vsext_vf4_list n (map u` |
| `xc_W07_vsub_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A x R, 0 <= n -> PL.vsub_rel n A x R -> forall j, 0 <= j < n -> Znth j (rv_vsub_vx_i32_list n (map u32 A) x) 0 = u32 (Znth j R 0).` |
| `xc_W07_vmul_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A B R, 0 <= n -> PL.vmul_rel n A B R -> forall j, 0 <= j < n -> Znth j (rv_vmul_vv_i32_list n (map u32 A) (map u32 B)) 0 = u32 (Znth j R 0).` |
| `xc_W07_vmslt_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A x R, 0 <= n -> -2147483648 <= x < 2147483648 -> (forall j, 0 <= j < n -> -2147483648 <= Znth j A 0 < 2147483648) -> PL.vmslt_rel n A x R -> forall ` |
| `xc_W07_vmerge_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A0 A1 M R, 0 <= n -> PL.vmerge_rel n A0 A1 M R -> forall j, 0 <= j < n -> Znth j (rv_vmerge_vvm_list n (map u32 A0) (map u32 A1) M) 0 = u32 (Znth j R` |
| `xc_W07_vfmv_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n x R, 0 <= n -> PL.vfmv_rel n x R -> forall j, 0 <= j < n -> Znth j (rv_vfmv_v_f_list n (bits32 x)) 0 = u32 (Znth j R 0).` |
| `xc_W07_vfmerge_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A0 x M R, 0 <= n -> PL.vfmerge_rel n A0 x M R -> forall j, 0 <= j < n -> Znth j (rv_vfmerge_vfm_list n (map u32 A0) (bits32 x) M) 0 = u32 (Znth j R 0` |
| `xc_W07_vnclip16_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A R, 0 <= n -> (forall j, 0 <= j < n -> -2147483648 <= Znth j A 0 < 2147483648) -> PL.vnclip16_rel n A R -> forall j, 0 <= j < n -> Znth j (rv_vnclip` |
| `xc_W07_vnclip8_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A R, 0 <= n -> (forall j, 0 <= j < n -> -32768 <= Znth j A 0 < 32768) -> PL.vnclip8_rel n A R -> forall j, 0 <= j < n -> Znth j (rv_vnclip_16_8_list ` |
| `xc_W07_vle8_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A R, 0 <= n -> PL.vle8_rel n A R -> forall j, 0 <= j < n -> Znth j (rv_vle_s8_list n A) 0 = u8 (Znth j R 0).` |
| `xc_W07_vse8_res` | 证明相等 / 蕴含（在所述对应下） | `: forall n m V W, 0 <= n -> n <= Zlength V -> (forall j, 0 <= j < n -> -128 <= Znth j V 0 < 128) -> PL.vse8_res n m V W = rv_vse_s8_list n (map u8 V) ++ sublist` |
| `xc_W07_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, PL.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |
| `xc_W07_vsetvl_of_vsl` | 证明相等 / 蕴含（在所述对应下） | `: forall N vf a, vsl_ok N vf -> 0 < a -> PL.vsetvl_rel N a (vsl_app vf a).` |
| `xc_W07_lane_vfmul` | 相等（至多差 NaN payload：nan_eqv） | `: forall a b, nan_eqv (u32 (PL.lane_vfmul a b)) (rv_fmul (u32 a) (u32 b)).` |
| `xc_W07_lane_vfadd` | 相等（至多差 NaN payload：nan_eqv） | `: forall a x, nan_eqv (u32 (PL.lane_vfadd a x)) (rv_fadd (u32 a) (bits32 x)).` |
| `xc_W07_lane_vfmul_exact_unless_nan` | 证明相等 / 蕴含（在所述对应下） | `: forall a b, isnan32 (rv_fmul (u32 a) (u32 b)) = false -> u32 (PL.lane_vfmul a b) = rv_fmul (u32 a) (u32 b).` |
| `xc_W07_lane_vfadd_exact_unless_nan` | 证明相等 / 蕴含（在所述对应下） | `: forall a x, isnan32 (rv_fadd (u32 a) (bits32 x)) = false -> u32 (PL.lane_vfadd a x) = rv_fadd (u32 a) (bits32 x).` |
| `xc_W07_vfmul_counterexample` | 反例（vm_compute 证明两者不等，给出具体输入） | `: PL.lane_vfmul 2139095040 0 = 2139095041 /\ rv_fmul 2139095040 0 = 2143289344.` |
| `xc_W07_vfadd_counterexample` | 反例（vm_compute 证明两者不等，给出具体输入） | `: PL.lane_vfadd 2139095040 (of32 4286578688) = 2139095041 /\ rv_fadd 2139095040 (bits32 (of32 4286578688)) = 2143289344.` |
| `xc_W07_zero_sign` | 证明相等 / 蕴含（在所述对应下） | `: forall s, sign32 (bits32 (Binary.B754_zero 24 128 s)) = s.` |
| `xc_W07_bits_nan_pkg` | 证明相等 / 蕴含（在所述对应下） | `: isnan32 (bits32 fp32_nan) = true.` |
| `xc_W07_rvv_fmax` | 相等（至多差 NaN payload：nan_eqv） | `: forall a b, nan_eqv (bits32 (PR.rvv_fmax a b)) (rv_fmax (bits32 a) (bits32 b)).` |
| `xc_W07_rvv_fmin` | 相等（至多差 NaN payload：nan_eqv） | `: forall a b, nan_eqv (bits32 (PR.rvv_fmin a b)) (rv_fmin (bits32 a) (bits32 b)).` |
| `xc_W07_lane_vfmax` | 相等（至多差 NaN payload：nan_eqv） | `: forall a x, nan_eqv (u32 (PL.lane_vfmax a x)) (rv_fmax (u32 a) (bits32 x)).` |
| `xc_W07_lane_vfmin` | 相等（至多差 NaN payload：nan_eqv） | `: forall a x, nan_eqv (u32 (PL.lane_vfmin a x)) (rv_fmin (u32 a) (bits32 x)).` |
| `xc_W07_lane_vfcvt` | 证明相等 / 蕴含（在所述对应下） | `: forall a, -2147483648 <= a < 2147483648 -> u32 (PL.lane_vfcvt a) = rv_fcvt_f_x (u32 a).` |
| `xc_W07_vfmul_rel` | 相等（至多差 NaN payload：nan_eqv） | `: forall n A B R, 0 <= n -> PL.vfmul_rel n A B R -> forall j, 0 <= j < n -> nan_eqv (Znth j (rv_vfmul_vv_list n (map u32 A) (map u32 B)) 0) (u32 (Znth j R 0)).` |
| `xc_W07_vfadd_rel` | 相等（至多差 NaN payload：nan_eqv） | `: forall n A x R, 0 <= n -> PL.vfadd_rel n A x R -> forall j, 0 <= j < n -> nan_eqv (Znth j (rv_vfadd_vf_list n (map u32 A) (bits32 x)) 0) (u32 (Znth j R 0)).` |
| `xc_W07_vfmax_rel` | 相等（至多差 NaN payload：nan_eqv） | `: forall n A x R, 0 <= n -> PL.vfmax_rel n A x R -> forall j, 0 <= j < n -> nan_eqv (Znth j (rv_vfmax_vf_list n (map u32 A) (bits32 x)) 0) (u32 (Znth j R 0)).` |
| `xc_W07_vfmin_rel` | 相等（至多差 NaN payload：nan_eqv） | `: forall n A x R, 0 <= n -> PL.vfmin_rel n A x R -> forall j, 0 <= j < n -> nan_eqv (Znth j (rv_vfmin_vf_list n (map u32 A) (bits32 x)) 0) (u32 (Znth j R 0)).` |
| `xc_W07_vfcvt_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall n A R, 0 <= n -> (forall j, 0 <= j < n -> -2147483648 <= Znth j A 0 < 2147483648) -> PL.vfcvt_rel n A R -> forall j, 0 <= j < n -> Znth j (rv_vfcvt_f_x` |
| `xc_nan_W07_fmax_nan_operand` | NaN 无关性引理 | `: forall a b, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 b = false -> PR.rvv_fmax a b = b.` |
| `xc_nan_W07_fmin_nan_operand` | NaN 无关性引理 | `: forall a b, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 b = false -> PR.rvv_fmin a b = b.` |
| `xc_nan_W07_clamp` | NaN 无关性引理 | `: forall acc scale minb maxb, -2147483648 <= acc < 2147483648 -> -2147483648 <= scale < 2147483648 -> isnan32 (bits32 minb) = false -> isnan32 (bits32 maxb) = f` |
