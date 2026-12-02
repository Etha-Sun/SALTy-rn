# 交叉核对 W06rvv（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W06rvv.v

```
Cross-check W06 (RVV side) against the unified library.  Package functions: vsetvl_rel, lut_list (LutSpec.v).
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W06rvv_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, LutSpec.LutSpec.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |
| `xc_W06rvv_lut_list` | 证明相等 / 蕴含（在所述对应下） | `: forall TB X vl, 0 <= vl <= Zlength X -> LutSpec.LutSpec.lut_list TB (sublist 0 vl X) = rv_vluxei8_list vl TB X.` |
| `xc_W06rvv_vle8_shape` | 证明相等 / 蕴含（在所述对应下） | `: forall L vl, 0 <= vl <= Zlength L -> sublist 0 vl L = rv_vle_u8_list vl L.` |
| `xc_W06rvv_vse8_shape` | 证明相等 / 蕴含（在所述对应下） | `: forall V vl, 0 <= vl <= Zlength V -> sublist 0 vl V = rv_vse_u8_list vl V.` |
