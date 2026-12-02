# intrinsics v1.7.4

在完整 v1.7.3 副本上追加 31 个 RVV provider、8 个 NEON provider，以及 3 个 VLEN 下的可选 AVL=0 命名合同。v1.7.3 原有部分逐字节不变；默认头只在末尾追加新内容，旧模型仅追加定义和引理，其他旧文件哈希不变。

完整门禁：

```sh
python3 check.py --jobs 32 --run-dir <empty-directory>
```

`status.json` 包含入口及每个子进程的完整命令行、退出码、墙钟、有限内存/timeout 与 Python resource 统计。只有完整运行可 rc=0；`--stage` 调试运行统一 rc=3。无需 `/usr/bin/time`。每次门禁重新运行差分、模型计算和负对照，历史记录不参与判定。

接口选择、别名及边界见 [v174/RELEASE-NOTES.zh-CN.md](v174/RELEASE-NOTES.zh-CN.md)。新版本身份钉在 `MANIFEST-v174.json` / `SHA256SUMS-v174`；旧 `MANIFEST-v173.json` / `SHA256SUMS` 仅保留历史来源。

下表是每条新合同每个 VLEN 的用例数；每条 RVV 都运行 QEMU 7.2、11.1.3、11.1.3 all-ones-tail 三种配置。模型对 active lane（`_tu`、copy、vget、reinterpret 为全寄存器）逐比特比较；每组还有逐位翻转负对照。QCP 对每条新合同生成并符号执行同形 caller，生成的 Coq goal 编译检查所有导入符号与类型。

| 新 RVV 合同 | 128 用例 | 256 用例 | 512 用例 |
|---|---:|---:|---:|
| `qcp_p_vfsub_vv_f32m2` | 129 | 101 | 99 |
| `qcp_p_vfsub_vv_f32m8` | 99 | 122 | 182 |
| `qcp_p_vfmul_vv_f32m8` | 99 | 122 | 182 |
| `qcp_p_vfdiv_vv_f32m4` | 101 | 99 | 122 |
| `qcp_p_vfsqrt_v_f32m8` | 81 | 113 | 177 |
| `qcp_p_vmslt_vx_i32m8_b4` | 81 | 113 | 177 |
| `qcp_p_vfmul_vf_f32m8_mu` | 129 | 161 | 225 |
| `qcp_p_vmax_vx_i8m8` | 177 | 305 | 561 |
| `qcp_p_vmin_vx_i8m8` | 177 | 305 | 561 |
| `qcp_p_vmaxu_vx_u8m8` | 177 | 305 | 561 |
| `qcp_p_vminu_vx_u8m8` | 177 | 305 | 561 |
| `qcp_p_vse8_v_i8m8` | 177 | 305 | 561 |
| `qcp_p_vwadd_wv_i16m4_tu` | 81 | 113 | 177 |
| `qcp_p_vget_v_i32m2_i32m1` | 72 | 72 | 72 |
| `qcp_p_vadd_vv_i32m1` | 53 | 57 | 65 |
| `qcp_p_vget_v_i32m4_i32m2` | 72 | 72 | 72 |
| `qcp_p_vadd_vv_i32m2` | 57 | 65 | 81 |
| `qcp_p_vget_v_i32m8_i32m4` | 72 | 72 | 72 |
| `qcp_p_vadd_vv_i32m4` | 65 | 81 | 113 |
| `qcp_p_vmv_v_x_i32m1` | 53 | 57 | 65 |
| `qcp_p_vredsum_vs_i32m1_i32m1` | 53 | 57 | 65 |
| `qcp_p_vmv_x_s_i32m1_i32` | 72 | 72 | 72 |
| `qcp_p_vmv_x_s_u32m1_u32` | 72 | 72 | 72 |
| `qcp_p_vwaddu_wv_u16m4` | 81 | 113 | 177 |
| `qcp_p_vwaddu_vx_u16m4` | 81 | 113 | 177 |
| `qcp_p_vwredsumu_vs_u16m4_u32m1` | 81 | 113 | 177 |
| `qcp_p_vfwcvt_f_x_v_f32m8` | 81 | 113 | 177 |
| `qcp_p_vwsubu_vx_u16m4` | 81 | 113 | 177 |
| `qcp_p_vreinterpret_v_u16m4_i16m4` | 72 | 72 | 72 |
| `qcp_p_copy_vbool4_t` | 72 | 72 | 72 |
| `qcp_p_copy_vuint32m1_t` | 72 | 72 | 72 |

| 新 NEON 合同 | 用例 | 比较 lane |
|---|---:|---:|
| `qcpo_vpadalq_s8` | 160 | 1280 |
| `qcpo_vpadalq_s16` | 160 | 640 |
| `qcpo_vmulq_s8` | 160 | 2560 |
| `qcpo_vaddvq_s32` | 160 | 160 |
| `qcpo_vpadalq_u8` | 160 | 1280 |
| `qcpo_vpadalq_u16` | 160 | 640 |
| `qcpo_vmulq_u8` | 160 | 2560 |
| `qcpo_vaddvq_u32` | 160 | 160 |

NEON 运行两版 QEMU AArch64；语义是指定位宽回绕、signed/unsigned widening pairwise accumulate 和 scalar horizontal add。真实指令映射按 [Arm ACLE](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html) 核对。

可选 `__riscv_vsetvl_e8m2` 的 `avl0` 合同：VLEN128/256/512 分别 110/206/398 个 AVL（含 0、所有 0..3N+8、2^31/2^63/2^64 边界），三个 QEMU 配置；核对关系式、同 AVL 确定性，0→1 是负对照。两个 sum reduction 另以运行时 vl=0 检查已初始化目标整个寄存器不写入。

浮点池包含正负 signaling/quiet NaN（不同 payload）、±Inf、±0、最小/最大非规格数、规格数边界、舍入敏感值，以及随机位模式。新 vv 浮点算术覆盖池的所有两两组合，`_mu` 包含全零/全一/混合 mask。整数池包含各位宽边界、回绕和随机数；所有寄存器输入均在对应无符号 cell 范围内。

每次运行的 `coverage.json` 给出每项实际用例数、比较 lane、QEMU 配置和 Coq 检查文件。`baseline-comparison.json` 给出全部旧合同逐字比较及变异拒绝证据，`request-coverage.json` 对齐 12 份请求。交付报告在维护 workspace 的 `REPORT.md`；包内 `evidence/` 为交付时的历史快照，门禁不信任或复用它们。

验证范围：新 provider 的前端接受、模型/长度引理、真实指令差分证据。不是整核等价性证明；没有新增公理，也没有把测试宣称为对所有输入的 ISA 语义可靠性证明。

测试观察边界：普通 agnostic 输出仅保存 active prefix，不读取或保存 agnostic tail；TU 与整寄存器操作检查整个已定义结果。plain C intrinsic 在 vl=0 没有已定义、可观察的返回 lane，harness 对这类空前缀不求值；零 VL 的实际指令“不写目标”由带已初始化 passthrough 的边界探针单独检查。
