# 交叉核对 W14（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W14.v

```
Cross-check W14 (f32-rmax, RVV side) <-> unified library lib/rvv/RvvModel.v.
   Package (verbatim copies under pkg/, logical names RmaxF32 / RvvLib): RmaxF32.LaneBase (bits32, of32), RmaxF32.Core (isnanb, key, kmax, vgen),
   RvvLib.RvvLanes (canon_nan, rvv_fmax, vle32_list, vfmax_tu_list, vredmax_val, vsetvl_rel, vsl_ok, vsl_app).
   Representation: both sides use float32 bit patterns (Z in [0,2^32)), unsigned UIntArray lanes: no conversion needed.
   Status per function (see XC_W14.md): vsetvl_rel / vsl_ok / vsl_app / bits32 / canon_nan / vle32_list / vfmax_tu_list / vredmax_val:
   proved (the last two relative to the pointwise agreement of rvv_fmax and rv_fmax, which is
   (a) PROVED when an operand is a NaN, (b) only CHECKED by vm_compute on a pool of 1091 x 1091 bit-pattern pairs when both are numbers:
   the proof that the key order of W14 (kmax) is Flocq's Bcompare order was not completed; xc/FloatOrder.v is an unfinished attempt and is not used).
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W14_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, WL.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |
| `xc_W14_vsl_ok` | 证明相等 / 蕴含（在所述对应下） | `: forall N vf, WL.vsl_ok N vf <-> vsl_ok N vf.` |
| `xc_W14_vsl_app` | 证明相等 / 蕴含（在所述对应下） | `: forall vf a, WL.vsl_app vf a = vsl_app vf a.` |
| `xc_W14_bits32` | 证明相等 / 蕴含（在所述对应下） | `: forall x, WB.bits32 x = bits32 x.` |
| `xc_W14_of32` | 证明相等 / 蕴含（在所述对应下） | `: forall z, WB.of32 z = of32 z.` |
| `xc_W14_canon_nan` | 证明相等 / 蕴含（在所述对应下） | `: WL.canon_nan = cnan_bits.` |
| `xc_W14_isnanb` | 证明相等 / 蕴含（在所述对应下） | `: forall z, WC.isnanb z = isnan32 z.` |
| `xc_W14_rvv_fmax_nan` | 证明相等 / 蕴含（在所述对应下） | `: forall a b, isnan32 a = true \/ isnan32 b = true -> WL.rvv_fmax a b = rv_fmax a b.` |
| `xc_W14_rvv_fmax_pool_checked` | 反例（vm_compute 证明两者不等，给出具体输入） | `: xc_W14_fmax_agree_b = true.` |
| `xc_W14_vgen` | 证明相等 / 蕴含（在所述对应下） | `: forall {A : Type} (n : Z) (f : Z -> A), 0 <= n -> WC.vgen n f = vgen n f.` |
| `xc_W14_vfmax_tu_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl M Y, (forall j, 0 <= j < Zlength M -> j < vl -> WL.rvv_fmax (Znth j M 0) (Znth j Y 0) = rv_fmax (Znth j M 0) (Znth j Y 0)) -> WL.vfmax_tu_list vl M ` |
| `xc_W14_sublist_all` | 证明相等 / 蕴含（在所述对应下） | `: forall {A : Type} (l : list A), sublist 0 (Zlength l) l = l.` |
| `xc_W14_vle32_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl L n, 0 <= vl -> vl <= Zlength L -> n = Zlength L -> WL.vle32_list vl L = rv_vle_f32_list vl (sublist 0 n L).` |
| `xc_W14_rv_fmax_range` | 证明相等 / 蕴含（在所述对应下） | `: forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= rv_fmax a b < 4294967296.` |
| `xc_W14_vredmax_val` | 证明相等 / 蕴含（在所述对应下） | `: forall vl V init, (forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> WL.rvv_fmax a b = rv_fmax a b) -> 0 <= init < 4294967296 -> Forall (fun z => 0 <=` |
