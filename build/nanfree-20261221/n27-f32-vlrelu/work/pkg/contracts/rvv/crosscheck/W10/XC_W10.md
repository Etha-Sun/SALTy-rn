# 交叉核对 W10（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W10.v

```
Cross-check W10 (f32-vsigmoid RVV contracts: RvvLanes.v lane functions, RvvLists.v list functions; logical SigLanes) against the
   unified library.  W10 registers are UIntArray bit lanes, exactly the library's cells (no representation change), W10's float
   scalars are fp32 values (library: bit patterns, bits32 s).
   Results:
   - exact equality (for inputs in the cell domain [0, 2^32)): vor_vx, vsll_vx, vmflt_vf, vmslt_vx, vfmerge_vfm, vmerge_vvm,
     3 x vreinterpret, vle32, vse32, vsetvl_rel;
   - equality up to the NaN payload (Forall2 nan_eqv), plus a concrete input on which they differ: vfadd_vv, vfadd_vf, vfsub_vf,
     vfrsub_vf, vfmul_vv, vfmul_vf, vfdiv_vv (W10 uses QCP FloatLib fp32_*: NaN = 0x7f800001; hardware and library: 0x7fc00000).
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W10_vfadd_vv_list` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl X Y, Forall2 nan_eqv (W10R.vfadd_vv_list vl X Y) (rv_vfadd_vv_list vl X Y).` |
| `xc_W10_vfadd_vf_list` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl X (s : fp32), Forall2 nan_eqv (W10R.vfadd_vf_list vl X s) (rv_vfadd_vf_list vl X (bits32 s)).` |
| `xc_W10_vfsub_vf_list` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl X (s : fp32), Forall2 nan_eqv (W10R.vfsub_vf_list vl X s) (rv_vfsub_vf_list vl X (bits32 s)).` |
| `xc_W10_vfrsub_vf_list` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl X (s : fp32), Forall2 nan_eqv (W10R.vfrsub_vf_list vl X s) (rv_vfrsub_vf_list vl X (bits32 s)).` |
| `xc_W10_vfmul_vv_list` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl X Y, Forall2 nan_eqv (W10R.vfmul_vv_list vl X Y) (rv_vfmul_vv_list vl X Y).` |
| `xc_W10_vfmul_vf_list` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl X (s : fp32), Forall2 nan_eqv (W10R.vfmul_vf_list vl X s) (rv_vfmul_vf_list vl X (bits32 s)).` |
| `xc_W10_vfdiv_vv_list` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl X Y, Forall2 nan_eqv (W10R.vfdiv_vv_list vl X Y) (rv_vfdiv_vv_list vl X Y).` |
| `xc_W10_nan_payload` | 反例（vm_compute 证明两者不等，给出具体输入） | `: W10R.vfmul_vv_list 1 [2139095040] [0] = [2139095041] /\ rv_vfmul_vv_list 1 [2139095040] [0] = [2143289344] /\ W10R.vfadd_vv_list 1 [2139095040] [4286578688] =` |
| `xc_W10_vor_vx_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X s, 0 <= vl -> 0 <= s < 4294967296 -> W10R.vor_vx_list vl X s = rv_vor_vx_u32_list vl X s.` |
| `xc_W10_vsll_vx_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X s, 0 <= vl -> W10R.vsll_vx_list vl X s = rv_vsll_vx_u32_list vl X s.` |
| `xc_W10_vmflt_vf_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X (s : fp32), 0 <= vl -> W10R.vmflt_vf_list vl X s = rv_vmflt_vf_list vl X (bits32 s).` |
| `xc_W10_vmslt_vx_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X s, 0 <= vl -> -2147483648 <= s < 2147483648 -> (forall j, 0 <= j < vl -> cell (Znth j X 0)) -> W10R.vmslt_vx_list vl X s = rv_vmslt_vx_list vl X s` |
| `xc_W10_vfmerge_vfm_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X (s : fp32) M, 0 <= vl -> (forall j, 0 <= j < vl -> cell (Znth j X 0)) -> W10R.vfmerge_vfm_list vl X s M = rv_vfmerge_vfm_list vl X (bits32 s) M.` |
| `xc_W10_vmerge_vvm_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl X Y M, 0 <= vl -> (forall j, 0 <= j < vl -> cell (Znth j X 0) /\ cell (Znth j Y 0)) -> W10R.vmerge_vvm_list vl X Y M = rv_vmerge_vvm_list vl X Y M.` |
| `xc_W10_vreinterpret_f32_u32_list` | 证明相等 / 蕴含（在所述对应下） | `: forall X, Forall cell X -> W10R.vreinterpret_f32_u32_list X = rv_vreinterpret X.` |
| `xc_W10_vreinterpret_u32_f32_list` | 证明相等 / 蕴含（在所述对应下） | `: forall X, Forall cell X -> W10R.vreinterpret_u32_f32_list X = rv_vreinterpret X.` |
| `xc_W10_vreinterpret_f32_i32_list` | 证明相等 / 蕴含（在所述对应下） | `: forall X, Forall cell X -> W10R.vreinterpret_f32_i32_list X = rv_vreinterpret X.` |
| `xc_W10_vle32_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl L, W10R.vle32_list vl L = rv_vle_f32_list vl L.` |
| `xc_W10_vse32_list` | 证明相等 / 蕴含（在所述对应下） | `: forall vl V, W10R.vse32_list vl V = rv_vse_f32_list vl V.` |
| `xc_W10_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, SigLanes.Vsetvl.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |

## XC_W10_sigmoid.v

```
placeholder, filled below
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
