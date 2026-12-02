# RVV 内建函数契约的差分测试 (faithfulness evidence, 不是证明)

目标: `xnn_f32_ibilinear_ukernel__rvv_u4v` (e32, LMUL=4) 的内建函数契约
(`dev/rvv128/decls.h`, 之后为 `shim/rvv/decls.h.in`) 里出现的 Coq 命名函数
`vsetvl_rel, vle_lanes, vsub_lanes, vadd_lanes, vmulf_lanes, vse_vals`(+ `ib_write`)
与真实 RVV 指令逐位一致。这些函数原先在 `proof/bridge/IbSpec/IbSpec.v` 第 86-97 行, 现在
在 `shim/rvv/RvvLanes.v`(逐字相同, 并 import IbSpec); 驱动两种布局都支持, 并且在运行时
拷贝当前文件来编译, 所以测的就是包里当前的文本。

## 文件
- `proof/difftest/rvv_dt.c`: 真实 intrinsics 测试程序 (`__riscv_vsetvl_e32m4`, `vle32_v_f32m4`, `vfsub_vv`, `vfadd_vv`,
  `vfmul_vf`, `vse32_v_f32m4`), 打印观测到的行为。启动时 `csrw frm,0` 并读回 (RNE), 参数 argv[2] 可设 frm (负控制用 RTZ)。
- `proof/lib/rvv_difftest.py`: `run_rvv_difftest(pkg, run, flags, execute, tools_dir, vlens)` (check.py 钩子,
  与 W04 的 `run_difftest` 同形); 单独运行 `python3 proof/lib/rvv_difftest.py --run-dir <dir>` (需在 `qcp-env`
  环境内, 例如 `.local/qcp/env-exec.sh`), 日志写到 `logs/rvvdt-*`。

## 方法
1. zig clang (`-target riscv64-linux-musl -mcpu=baseline_rv64+v -O1 -ffp-contract=off`) 交叉编译, 在
   `qemu-riscv64-static -cpu rv64,v=true,vlen=N,vext_spec=v1.0` 上跑 VLEN=128/256/512 (VLMAX = 16/32/64)。
2. Coq 侧: 生成 `rvvN_dt.v`, 在 QCP 环境里用 `Compute` (vm_compute) 对同样的输入求值命名函数
   (Flocq binary32, `fp32_add/sub/mul` = round-to-nearest-even); `vsetvl_rel` 是关系, 对每个观测样例用
   `unfold vsetvl_rel; lia` 逐个证明 (同时证明契约后置条件 `1<=vl<=avl`, `vl<=N`)。
3. 比较: 只比较 lane `0..vl-1`。模型结果为 NaN 的 lane, 硬件只需也是某个 NaN (不比 payload/符号);
   其余逐位相同 (含 ±0 符号)。`vse` 比较整个目标数组 (含 `[0,s)` 与 `[s+vl, ..)` 的 guard 单元,
   即 `ib_write(L, s, vse_vals vl A)`); 另外 harness 自己对 vle/vsub/vadd/vmulf 的目标缓冲区检查 `>= vl` 的 sentinel
   (`GUARD 0`)。
4. 输入: 边界池 (±0, ±1, 最小/最大次正规数, 最大有限数, ±Inf, qNaN, sNaN, 2^-24 等舍入平局点, 随机比特),
   7 种随机模式 (全随机 / 指数在 1.0 附近 / 次正规 / 溢出 / 乘积下溢 / 近似抵消 `B=A^小扰动` / 混合);
   每个 vl in 0..VLMAX 各 12 组; 每个 avl 扫描值 (0..3*VLMAX+8, 随机, 大到 2^63-1) 经 `vsetvl` 返回的 vl 各 1 组;
   边界池笛卡尔积 (38x38) 打包进满宽向量; 每个池标量 s 乘每个池值; 额外 150 组满宽随机。
   `vle` 用 `k in 0..7` 的偏移, `vse` 用 `s in 0..15` 的偏移。
   注意 vle 只能通过 vse 观测 (vle -> vse 同一 vl), 其正确性是 "vle 后接 vse" 的组合性质。

## 命令
```
cd work
.local/qcp/env-exec.sh python3 proof/lib/rvv_difftest.py --run-dir scratch/rvvdt/final     # 实际: scratch/rvvdt/final.sh
# 结果: logs/rvvdt-final.log (摘要 JSON), logs/rvvdt-final.rc (= 0), logs/rvvdt-difftest_rvv{128,256,512}.log (coqc 输出)
```
`.local/qcp/env-exec.sh` 在 repo 根 `/srv/home/yuechunsun/tools/lean` 下。耗时约 20 分钟 (512 的 coqc 占大头)。

## 结果 (最近一次, rc=0, 0 个不一致)
| 函数 @VLEN | 记录数 | 比较的 lane 数 | lane 不一致 | NaN 放宽 lane |
|---|---|---|---|---|
| vle @128/256/512 | 561 / 801 / 1281 | 7124 / 18464 / 54803 | 0 | 326 / 791 / 2104 |
| vfsub_vv = vsub_lanes | 614 / 809 / 1266 | 7972 / 18720 / 53843 | 0 | 814 / 1323 / 3016 |
| vfadd_vv = vadd_lanes | 614 / 809 / 1266 | 7972 / 18720 / 53843 | 0 | 819 / 1322 / 3000 |
| vfmul_vf = vmulf_lanes | 599 / 839 / 1319 | 7732 / 19680 / 57235 | 0 | 1286 / 3427 / 9018 |
| vse = ib_write(L,s,vse_vals) | 561 / 801 / 1281 | 17952 / 38448 / 102480 | 0 | 341 / 755 / 2112 |
| vsetvl_e32m4 satisfies vsetvl_rel | 169 / 217 / 313 (每例 lia 证明) | - | 0 | - |

QEMU 观测到 `vl = min(avl, VLMAX)` (满足三段式 vsetvl_rel, 但只覆盖其中最强的一种实现)。
算术函数的 "NaN 放宽" lane 全部是 payload/符号与模型不同 (模型输出固定的 NaN, 硬件输出 0x7fc00000), 其余 lane 逐位相同。
vle/vse 在 NaN 上模型与硬件 payload 也完全一致 (0 个差异)。

## 负控制 (均被检测到; 在最小 VLEN=128 上做)
| 变异 | 不一致 |
|---|---|
| vsub 交换操作数 | 581 条记录 |
| vadd 向零舍入 (Bplus mode_ZR) | 510 |
| vmulf 向零舍入 | 327 |
| vle 偏移多 1 | 548 |
| vse 写偏移 s+1 | 548 |
| vsetvl 关系换成 vl=avl | 141 例 |
| vsetvl 中间段换成恰好 ceil(avl/2) | 26 例 |
| 真实硬件 frm=RTZ 对 RNE 模型 (vsub / vadd / vmulf) | 507 / 510 / 327 |
`rvv_difftest.py` 在任一负控制没有被检测到时抛错。

## 局限
- 这是证据, 不是证明: 样例有限; 只测了 e32/m4 的这五个指令, VLEN 128/256/512。
- QEMU 7.2 (qemu-riscv64-static 7.2.0): vsetvl 总是返回 `min(avl, VLMAX)`, 不会走 "N<avl<2N 时 ceil(avl/2)<=vl<=N" 的其它合法取值,
  所以关系的中间段只在 vl=N 一端被测到; 真实芯片的其它实现没有测。
- 尾部策略 (tail agnostic/undisturbed) 没有测: 契约只写 lane 0..vl-1, 尾部 lane 任意; 只用默认 (tail agnostic) 的 intrinsic。
- 浮点只测了 frm=RNE; 不测 fflags; NaN 只要求 "是 NaN"。
- vle 与 vse 的 lane 内容通过 "vle 后 vse" 这一组合观测, 不是单独观测。
- 比较的是 Coq 模型, 不是 kernel 本身 (kernel 的正确性由 QCP 证明与另一套 difftest 负责)。
