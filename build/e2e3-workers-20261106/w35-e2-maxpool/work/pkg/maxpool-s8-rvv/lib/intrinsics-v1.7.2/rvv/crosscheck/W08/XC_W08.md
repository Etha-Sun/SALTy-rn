# 交叉核对 W08（自动生成的引理清单；对应关系说明见各 .v 文件的开头注释）

## XC_W08.v

```
Cross-check W08 (f32-ibilinear, RVV side) <-> unified library lib/rvv/RvvModel.v.
   Package (verbatim copies under pkg/): IbSpec.IbSpec (fz, lanes, ib_write) and IbShim.RvvLanes (vsetvl_rel, f32_of_lane, lane_of_f32,
   vle_lanes, vsub_lanes, vadd_lanes, vmulf_lanes, vse_vals).
   Memory shape: the package passes the WHOLE input array F (base b) and an element offset k, the result lists are
   vle_lanes vl k F = lanes vl (fun i => bits (F[k+i]));  the library (ruling 2) takes the same base + offset and applies
   rv_vle_f32_list vl (sublist k n L); xc_W08_vle_lanes proves they agree.  Stores: the package keeps the whole output array
   (OutFloatArray::full(b, tot, ib_write(L, s, vse_vals vl A))), the library stores exactly vl lanes (undef_full(p+s, vl) -> full)
   and frames the rest; xc_W08_ib_write_nth states the correspondence lane by lane.
   Arithmetic: vsub_lanes/vadd_lanes/vmulf_lanes use QCP FloatLib fp32_sub/add/mul: equal to the library up to the NaN payload
   (0x7f800001 instead of the hardware's 0x7fc00000): xc_W08_*_nan_eqv, with concrete counterexamples.
```

| 引理 | 类别 | 陈述（首行） |
|---|---|---|
| `xc_W08_Znth_app1` | 证明相等 / 蕴含（在所述对应下） | `: forall {A} (l1 l2 : list A) i d, 0 <= i < Zlength l1 -> Znth i (l1 ++ l2) d = Znth i l1 d.` |
| `xc_W08_Znth_app2` | 证明相等 / 蕴含（在所述对应下） | `: forall {A} (l1 l2 : list A) i d, Zlength l1 <= i -> Znth i (l1 ++ l2) d = Znth (i - Zlength l1) l2 d.` |
| `xc_W08_Znth_sublist` | 证明相等 / 蕴含（在所述对应下） | `: forall {A} (l : list A) lo hi i d, 0 <= lo -> 0 <= i -> i < hi - lo -> Znth i (sublist lo hi l) d = Znth (i + lo) l d.` |
| `xc_W08_Zlength_sublist` | 证明相等 / 蕴含（在所述对应下） | `: forall {A} (l : list A) lo hi, 0 <= lo <= hi -> hi <= Zlength l -> Zlength (sublist lo hi l) = hi - lo.` |
| `xc_W08_lanes_n_map` | 证明相等 / 蕴含（在所述对应下） | `: forall {A} (f : Z -> A) n i, IS.lanes_n f i n = map f (Zseq i n).` |
| `xc_W08_lanes_vgen` | 证明相等 / 蕴含（在所述对应下） | `: forall {A} (f : Z -> A) vl, IS.lanes vl f = vgen vl f.` |
| `xc_W08_vsetvl_rel` | 证明相等 / 蕴含（在所述对应下） | `: forall N avl vl, IL.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.` |
| `xc_W08_vsetvl_of_vsl` | 证明相等 / 蕴含（在所述对应下） | `: forall N vf a, vsl_ok N vf -> 0 < a -> IL.vsetvl_rel N a (vsl_app vf a).` |
| `xc_W08_f32_of_lane` | 证明相等 / 蕴含（在所述对应下） | `: forall z, IL.f32_of_lane z = of32 z.` |
| `xc_W08_lane_of_f32` | 证明相等 / 蕴含（在所述对应下） | `: forall x, IL.lane_of_f32 x = bits32 x.` |
| `xc_W08_Znth_indep` | 证明相等 / 蕴含（在所述对应下） | `: forall {A} (l : list A) i d1 d2, 0 <= i < Zlength l -> Znth i l d1 = Znth i l d2.` |
| `xc_W08_vle_lanes` | 证明相等 / 蕴含（在所述对应下） | `: forall vl k F, 0 <= vl -> 0 <= k -> k + vl <= Zlength F -> IL.vle_lanes vl k F = rv_vle_f32_list vl (sublist k (Zlength F) F).` |
| `xc_W08_vse_vals` | 证明相等 / 蕴含（在所述对应下） | `: forall vl A, 0 <= vl -> IL.vse_vals vl A = rv_vse_f32_list vl A.` |
| `xc_W08_ib_write_nth` | 证明相等 / 蕴含（在所述对应下） | `: forall (L X : list fp32) s i d, 0 <= s -> s + Zlength X <= Zlength L -> 0 <= i < Zlength L -> Znth i (IS.ib_write L s X) d = if i <? s then Znth i L d else if` |
| `xc_W08_ib_write_Zlength` | 证明相等 / 蕴含（在所述对应下） | `: forall (L X : list fp32) s, 0 <= s -> s + Zlength X <= Zlength L -> Zlength (IS.ib_write L s X) = Zlength L.` |
| `xc_W08_vsub_lanes_nan_eqv` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl A B, (forall j, 0 <= j < vl -> 0 <= Znth j A 0 < 4294967296) -> (forall j, 0 <= j < vl -> 0 <= Znth j B 0 < 4294967296) -> forall j, 0 <= j < vl -> ` |
| `xc_W08_vadd_lanes_nan_eqv` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl A B, (forall j, 0 <= j < vl -> 0 <= Znth j A 0 < 4294967296) -> (forall j, 0 <= j < vl -> 0 <= Znth j B 0 < 4294967296) -> forall j, 0 <= j < vl -> ` |
| `xc_W08_vmulf_lanes_nan_eqv` | 相等（至多差 NaN payload：nan_eqv） | `: forall vl A s, (forall j, 0 <= j < vl -> 0 <= Znth j A 0 < 4294967296) -> forall j, 0 <= j < vl -> nan_eqv (Znth j (IL.vmulf_lanes vl A s) 0) (Znth j (rv_vfmu` |
| `xc_W08_vmulf_counterexample` | 反例（vm_compute 证明两者不等，给出具体输入） | `: IL.vmulf_lanes 1 [2139095040] (of32 0) = [2139095041] /\ rv_vfmul_vf_list 1 [2139095040] 0 = [2143289344].` |
| `xc_W08_vsub_counterexample` | 反例（vm_compute 证明两者不等，给出具体输入） | `: (* inf - inf *) IL.vsub_lanes 1 [2139095040] [2139095040] = [2139095041] /\ rv_vfsub_vv_list 1 [2139095040] [2139095040] = [2143289344].` |
| `xc_W08_vadd_counterexample` | 反例（vm_compute 证明两者不等，给出具体输入） | `: (* inf + (-inf) *) IL.vadd_lanes 1 [2139095040] [4286578688] = [2139095041] /\ rv_vfadd_vv_list 1 [2139095040] [4286578688] = [2143289344].` |
