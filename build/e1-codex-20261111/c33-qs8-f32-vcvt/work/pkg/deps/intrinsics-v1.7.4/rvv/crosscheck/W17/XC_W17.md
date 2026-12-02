# 交叉核对 W17（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W17.v

```
Cross-check W17 (s8/u8 rmin/rmax/rminmax family, RVV side) <-> unified RVV library (lib/rvv/RvvModel.v).
   W17 keeps int8 lanes as SIGNED values and uint8 lanes as values in [0,255]; the library keeps unsigned cells (bit patterns).
   Correspondence: signed families: library cell = u8 (W17 lane); unsigned families: library cell = W17 lane.
   The same W17 functions vmax_tu_list / vmin_tu_list / rmax_fold / rmin_fold serve both the signed and the unsigned intrinsics
   (vmax/vmaxu, vmin/vminu, vredmax/vredmaxu, vredmin/vredminu); one lemma per use.
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W17_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, VekLib.RvvLanes.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |
| `xc_W17_vmax_tu_list_s8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl M Y, Forall in8 M -> Forall in8 Y -> rv_vmax_s8_tu_list vl (map u8 M) (map u8 Y) = map u8 (VekLib.RvvLanes.vmax_tu_list vl M Y).` |
| `xc_W17_vmin_tu_list_s8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl M Y, Forall in8 M -> Forall in8 Y -> rv_vmin_s8_tu_list vl (map u8 M) (map u8 Y) = map u8 (VekLib.RvvLanes.vmin_tu_list vl M Y).` |
| `xc_W17_vmax_tu_list_u8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl M Y, rv_vmax_u8_tu_list vl M Y = VekLib.RvvLanes.vmax_tu_list vl M Y.` |
| `xc_W17_vmin_tu_list_u8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl M Y, rv_vmin_u8_tu_list vl M Y = VekLib.RvvLanes.vmin_tu_list vl M Y.` |
| `xc_W17_rmax_fold_s8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl V init, in8 init -> Forall in8 V -> rv_vredmax_s8_val vl (map u8 V) (u8 init) = u8 (VekLib.Vspec.rmax_fold init (sublist 0 vl V)).` |
| `xc_W17_rmin_fold_s8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl V init, in8 init -> Forall in8 V -> rv_vredmin_s8_val vl (map u8 V) (u8 init) = u8 (VekLib.Vspec.rmin_fold init (sublist 0 vl V)).` |
| `xc_W17_rmax_fold_u8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl V init, rv_vredmax_u8_val vl V init = VekLib.Vspec.rmax_fold init (sublist 0 vl V).` |
| `xc_W17_rmin_fold_u8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl V init, rv_vredmin_u8_val vl V init = VekLib.Vspec.rmin_fold init (sublist 0 vl V).` |
| `xc_W17_vle8_i8m8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl L, 0 <= vl <= Zlength L -> rv_vle_s8_list vl L = map u8 (sublist 0 vl L).` |
| `xc_W17_vle8_u8m8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl L, 0 <= vl <= Zlength L -> rv_vle_u8_list vl L = sublist 0 vl L.` |
| `xc_W17_vle8_idx_u8` | 证明相等 / 蕴含（在所述对应下） | `: forall k vl L, 0 <= k -> 0 <= vl -> k + vl <= Zlength L -> rv_vle_u8_list vl (sublist k (Zlength L) L) = sublist k (k + vl) L.` |
| `xc_W17_vle8_i8m1` | 证明相等 / 蕴含（在所述对应下） | `: forall x, rv_vle_s8_list 1 [x] = [u8 x].` |
| `xc_W17_vle8_u8m1` | 证明相等 / 蕴含（在所述对应下） | `: forall x, inu8 x -> rv_vle_u8_list 1 [x] = [x].` |
| `xc_W17_vmv_x_s_i8` | 证明相等 / 蕴含（在所述对应下） | `: forall B, Forall in8 B -> rv_vmv_x_s_s8 (map u8 B) = Znth 0 B 0.` |
| `xc_W17_vmv_x_s_u8` | 证明相等 / 蕴含（在所述对应下） | `: forall B, Forall inu8 B -> rv_vmv_x_s_u8 B = Znth 0 B 0.` |
