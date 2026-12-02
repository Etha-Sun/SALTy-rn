# clib-rvv3：统一 intrinsic 库 v1.7.4（RVV/NEON 缺项，一次性补齐；监督者 2026-11-29）

你是统一库的维护者。基线是 `build/e2e3-workers-20261106/intrinsics-v1.7.3/`（只读）。先读：
- 它的 `README-v170.md` 到 `README-v173.md`；
- `INTRINSICS-RULINGS.zh-CN.md`（第 1–20 条约定）；
- `DESIGN-w32-intr-rvv-hvx.md`、`DESIGN-w31-intr-neon.md`；
- `rvv/gen_rvv.py` 和 `rvv/rvv_ops.json`（RVV 合同由生成器按表生成，**优先在表里加条目**，不要手写）；
- 新服务器的环境事实：`../E1-BATCH-NSV-20261129.zh-CN.md` 第 2 节（缺 `/usr/bin/time`，用仓库里的 zig 和 QEMU）。

## 需求
本批 E1 worker 的缺项清单都在下面这些文件里，请逐个完整阅读：
`../c20-f32-vsub/work/REQUEST-INTRINSIC.md`、`../c21-f32-vmul/…`、`../c23-f32-vdiv/…`、`../c24-f32-vsqrt/…`、`../c27-f32-vlrelu/…`、`../c28-f32-vcmul/…`、`../c29-s8-vclamp/…`、`../c30-u8-vclamp/…`、`../c31-qs8-rsum/…`、`../c32-qu8-rsum/…`、`../c33-qs8-f32-vcvt/…`、`../c34-qu8-f32-vcvt/…`（每个都是 `work/REQUEST-INTRINSIC.md`）。

多数缺项是已有算子在别的 LMUL（m2/m4/m8）、别的元素类型或 mask 变体（`_mu`、`_b4`）下的版本，以及对应的 `qcp_p_copy_*`、vsetvl、vle/vse。

## 要求
1. 在你的 `work/` 里建 `intrinsics-v1.7.4/`：
   - 先完整复制 v1.7.3，再做**只增不改**的追加。已有合同的文本必须逐字节不变，门禁要检查这一点：对 v1.7.3 里的每条合同做逐字比较。
2. 每条新合同都要满足：
   - 遵守 RULINGS：比特 lane，NaN 按 RISC-V 手册写，vsetvl 用 vf 参数化形式，store 用 undef 形式；
   - 按 VLEN 128/256/512 分别生成；
   - 被 QCP 解析检查覆盖；
   - **逐比特差分**：对真实指令跑 QEMU（7.2 和 11.1.3 都跑，三个 VLEN 都跑），用例要包含特殊值（各类 NaN、±Inf、±0、非规格数、整数边界）；
   - 有负对照。
3. 门禁脚本：从空目录跑 `check.py --jobs 32 --run-dir <空目录>`，rc=0，status.json 记录完整命令行。不要依赖 `/usr/bin/time`。
4. 写 `README-v174.md`：列出新增的每条合同和证据（用例数、结果），并写明 v1.7.3 原有部分逐字节不变。
5. 只在自己的 `work/` 里写文件。如果某个请求的语义拿不准，比如 mask/tail 策略或舍入模式，在 REPORT 里写清楚，把它跳过，其余照做。
6. 单次工具调用不超过 2 小时；本轮结束时不要留后台任务。
