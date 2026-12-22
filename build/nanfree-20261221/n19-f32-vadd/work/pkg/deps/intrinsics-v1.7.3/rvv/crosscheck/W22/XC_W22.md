# 交叉核对 W22（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W22.v

```
Cross-check W22 (f32-qs8-vcvt, RVV side) <-> unified library lib/rvv/RvvModel.v.
   Package functions (verbatim copies under pkg/, logical name CvtLanes): RvvLanes.v, RvvLists.v, CvtOps.v, LaneBase.v, Vsetvl.v.
   Correspondence: package lanes are bit patterns (Z): float lanes in [0,2^32); i32 lanes in [0,2^32); i16 in a 32-bit container
   (value < 2^16); i8 in a 32-bit container (value < 2^8).  The library cells are u32/u16/u8 with the same numerical values,
   so lists correspond element for element (no conversion).  Scalar float operands: package fp32 s <-> library bits32 s.
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W22_of32` | 证明相等 / 蕴含（在所述对应下） | `: CvtLanes.LaneBase.of32 = of32.` |
| `xc_W22_bits32` | 证明相等 / 蕴含（在所述对应下） | `: CvtLanes.LaneBase.bits32 = bits32.` |
| `xc_W22_vmap1_ext` | 证明相等 / 蕴含（在所述对应下） | `: forall f g vl X, (forall j, 0 <= j < vl -> f (Znth j X 0) = g (Znth j X 0)) -> PS.vmap1 f vl X = vmap1 g vl X.` |
| `xc_W22_vadd_vx_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X s, PS.vadd_vx_list vl X s = rv_vadd_vx_i32_list vl X s.` |
| `xc_W22_vfcvt_x_f_elem` | 证明相等 / 蕴含（在所述对应下） | `: forall a, PL.rvv_vfcvt_x_f (of32 a) = rv_fcvt_x_f a.` |
| `xc_W22_vfcvt_x_f_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X, PS.vfcvt_x_f_list vl X = rv_vfcvt_x_f_list vl X.` |
| `xc_W22_fmax_elem` | 证明相等 / 蕴含（在所述对应下） | `: forall a s, 0 <= a < 4294967296 -> bits32 (PL.rvv_vfmax_vf (of32 a) s) = rv_fmax a (bits32 s).` |
| `xc_W22_fmin_elem` | 证明相等 / 蕴含（在所述对应下） | `: forall a s, 0 <= a < 4294967296 -> bits32 (PL.rvv_vfmin_vf (of32 a) s) = rv_fmin a (bits32 s).` |
| `xc_W22_vfmax_vf_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X s, in_range_lanes vl X -> PS.vfmax_vf_list vl X s = rv_vfmax_vf_list vl X (bits32 s).` |
| `xc_W22_vfmin_vf_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X s, in_range_lanes vl X -> PS.vfmin_vf_list vl X s = rv_vfmin_vf_list vl X (bits32 s).` |
| `xc_W22_vfmul_vf_elem` | 相等（至多差 NaN payload：nan_eqv） | `: forall a s, 0 <= a < 4294967296 -> nan_eqv (bits32 (PL.rvv_vfmul_vf (of32 a) s)) (rv_fmul a (bits32 s)).` |
| `xc_W22_vfmul_vf_exact_unless_nan` | 证明相等 / 蕴含（在所述对应下） | `: forall a s, 0 <= a < 4294967296 -> isnan32 (rv_fmul a (bits32 s)) = false -> bits32 (PL.rvv_vfmul_vf (of32 a) s) = rv_fmul a (bits32 s).` |
| `xc_W22_vfmul_vf_list` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl X s, 0 <= vl -> in_range_lanes vl X -> Zlength (PS.vfmul_vf_list vl X s) = vl /\ Zlength (rv_vfmul_vf_list vl X (bits32 s)) = vl /\ (forall j, 0 <= ` |
| `xc_W22_vfmul_vf_counterexample` | 反例（vm_compute 证明两者不等，给出具体输入） | `: bits32 (PL.rvv_vfmul_vf (of32 2139095040) (of32 0)) = 2139095041 /\ rv_fmul 2139095040 (bits32 (of32 0)) = 2143289344.` |
| `xc_W22_vle32_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl (L : list fp32), PS.vle32_list vl L = rv_vle_f32_list vl L.` |
| `xc_W22_vle32_shape` | 证明相等 / 蕴含（在所述对应下） | `: forall vl n (L : list fp32), Zlength L = n -> rv_vle_f32_list vl (sublist 0 n L) = PS.vle32_list vl L.` |
| `xc_W22_vncvt16_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X, PS.vncvt16_list vl X = rv_vncvt_32_16_list vl X.` |
| `xc_W22_vncvt8_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X, PS.vncvt8_list vl X = rv_vncvt_16_8_list vl X.` |
| `xc_W22_vse8_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl V, PS.vse8_list vl V = rv_vse_s8_list vl V.` |
| `xc_W22_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, CvtLanes.Vsetvl.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |
| `xc_W22_vsetvl_of_vsl` | 证明相等 / 蕴含（在所述对应下） | `: forall N vf a, vsl_ok N vf -> 0 < a -> CvtLanes.Vsetvl.vsetvl_rel N a (vsl_app vf a).` |
| `xc_nan_W22_vfmax_nan_operand` | NaN 无关性引理 | `: forall a s, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 s = false -> PL.rvv_vfmax_vf a s = s.` |
| `xc_nan_W22_vfmin_nan_operand` | NaN 无关性引理 | `: forall a s, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 s = false -> PL.rvv_vfmin_vf a s = s.` |
| `xc_nan_W22_lane` | NaN 无关性引理 | `: forall x sc minb maxb : Z, 0 <= x < 4294967296 -> 0 <= sc < 4294967296 -> 0 <= minb < 4294967296 -> 0 <= maxb < 4294967296 -> isnan32 minb = false -> isnan32 ` |
