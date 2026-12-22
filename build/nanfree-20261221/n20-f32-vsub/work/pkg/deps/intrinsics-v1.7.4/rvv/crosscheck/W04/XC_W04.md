# 交叉核对 W04（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W04.v

```
Cross-check W04 (s8-rmax, RVV side) <-> unified RVV library (lib/rvv/RvvModel.v).
   W04 keeps int8 lanes as SIGNED values (CharArray, in8); the library keeps register cells as unsigned bit patterns.
   Correspondence used throughout: library cell = u8 (W04 lane).  Memory (CharArray) stays signed on both sides.
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W04_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, RmaxRvv.Lanes.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |
| `xc_W04_vsetvl_rel_from_vsl` | 证明相等 / 蕴含（在所述对应下） | `: forall N vf a, vsl_ok N vf -> 0 < a -> RmaxRvv.Lanes.vsetvl_rel N a (vsl_app vf a).` |
| `xc_W04_vmax_tu_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl M Y, Forall in8 M -> Forall in8 Y -> rv_vmax_s8_tu_list vl (map u8 M) (map u8 Y) = map u8 (RmaxRvv.Lanes.vmax_tu_list vl M Y).` |
| `xc_W04_rmax_fold` | 证明相等 / 蕴含（在所述对应下） | `: forall vl V init, in8 init -> Forall in8 V -> rv_vredmax_s8_val vl (map u8 V) (u8 init) = u8 (RmaxSpec.RmaxSpec.rmax_fold init (sublist 0 vl V)).` |
| `xc_W04_vle8_i8m8` | 证明相等 / 蕴含（在所述对应下） | `: forall vl L, 0 <= vl <= Zlength L -> rv_vle_s8_list vl L = map u8 (sublist 0 vl L).` |
| `xc_W04_vle8_i8m8_idx` | 证明相等 / 蕴含（在所述对应下） | `: forall k vl L, 0 <= k -> 0 <= vl -> k + vl <= Zlength L -> rv_vle_s8_list vl (sublist k (Zlength L) L) = map u8 (sublist k (k + vl) L).` |
| `xc_W04_vle8_i8m1` | 证明相等 / 蕴含（在所述对应下） | `: forall x, rv_vle_s8_list 1 [x] = [u8 x].` |
| `xc_W04_vmv_x_s_i8` | 证明相等 / 蕴含（在所述对应下） | `: forall B, Forall in8 B -> rv_vmv_x_s_s8 (map u8 B) = Znth 0 B 0.` |
