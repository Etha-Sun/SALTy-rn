# maxpool s8 包：x86（XNNPACK 原版）与 HVX（XNNPACK 模板实例，128 字节向量）等价

目标：XNNPACK `benchmark/XNNPACK` @ `867d5a34` 的 `src/s8-maxpool/gen/s8-maxpool-9p-minmax-sse41-u16.c`（A，x86）与同一仓库模板 `src/f32-maxpool/maxpool.c.in` 实例化出的 `impl/hvx/s8-maxpool-9p-minmax-hvx-u128.c`（B，HVX，`xnn_*_hvx_u128`，生成命令见 `ledger.json::sources.hvx.origin`，未手改）。
结论形式：在 `spec.c::equivalent` 的输入域内，两个 kernel 写出的输出数组在每个被写字节上相等（`spec/observation.v: outputs_related`），`equivalent` 返回 1。证明工具是 QCP 2.1.4，Coq 8.20.1；这是 C 文本在 QCP 语义下的部分正确性。

## 状态

- 规则工具 v1.23.8（`--isa hvx --alpha-rename-shadowed --u64-conv-provider --lp64-view`）：`(ptrdiff_t) kernel_elements` 由 R66 按 QCP 的 LP64 视图改写成 `qcp_conv_u64_s64(kernel_elements)`，被证明的单元与工具输出逐 token 一致。
- `[VEKTO-M-ilp32]`（用户 2026-11-22 签字）：Hexagon 是 ILP32，QCP 只有 LP64 模型；证明未覆盖 (1) 32 位回绕本身的行为，(2) 指针数组（maxpool 的间接指针数组与 `input_increment`）按 8 字节指针建模、真机为 4 字节。条文见 `ledger.json::conditions` 与 `research/project-plan-20261102/CONDITIONS.zh-CN.md`。

## 唯一入口

```
python3 proof/check.py --jobs 32 --run-dir <空目录，离仓库根不超过 5 层>
```
退出码 0 才算通过；`<空目录>/status.json` 记录完整命令行、每道门禁和阶段。`--stages` 只用于调试（得到退出码 3，`partial: true`）。不接受任何 `--update*` 开关。

## 需要人工审阅的部分（可信基）

| 文件 | 审阅内容 |
|---|---|
| `spec.c` | 输入域（`Require`）、调用过程、`Ensure`、登记的条件（`[VEKTO-...]`） |
| `spec/observation.v` | `outputs_related`：两个输出数组等长，且在每个像素每个通道被写的字节位置（`p * oinc + c`）上相等；跨距空隙不观察 |
| `proof/bridge/bridge.c` | 两个 kernel 的合同；`check.py` 逐字比较它与各 kernel 证明所用的合同（空白归一化，含变异自测） |
| `ledger.json` | 环境前提、条件、钉住的哈希（源码、工具、库、单元、goal、证明文件） |
| `proof/assumptions-allowlist.txt` | `Print Assumptions` 允许出现的公理（Coq 标准库经典公理、QCP 2.1.4 的 C 语义参数/公理） |
| `lib/intrinsics-v1.7.2/` | 统一 intrinsic 合同库（vendored，`SHA256SUMS` 钉死；其差分测试由 `check.py` 的 s9 阶段重跑）。HVX 的 `xnn_*` SIMD wrapper 合同在 `hvx/hvx_wrapper_contracts.h` |

不需要审阅：`impl/x86`（逐字节原版，只核 sha256 与 XNNPACK 检出）、`impl/hvx`（XNNPACK 模板的实例，哈希钉死）、`proof/lowered/`（规则工具输出，门禁重新生成并比对）、`proof/coq/`、`proof/units/`（带注释的 QCP 输入，门禁核对 C token 与 lowered 输出一致）。

## 门禁（check.py 阶段）

s0 身份；s1 规则工具重跑（x86 先 `gcc -E` 加 shim；HVX 直接对实例化文件）；s2 单元 token 比对（注释以外只允许 `qcp_assume_aligned` 调用，每条 R64 记录一条；HVX 单元对 `XNN_FORCE_REALIZATION` 的空定义要由 XNNPACK 的 common.h 里该宏的定义（空模板 asm，只有输入操作数）来佐证）；s3 库与模型库编译；s4 策略（StrategyCheck + 证明，x86 / hvx / spec 三套）；s5 四个 QCP 单元（x86 wrapper、x86 kernel、HVX kernel、spec）：QCP 重生成并逐字节比对 goal、B1 扫描、编译、`Module VC_Correctness : VC_Correct`、Print Assumptions；s6 合同相等与变异自测；s7 调用闭包；s8 非空性见证（语句由 `spec.c` 机械生成）；s9 库门禁（差分测试重跑）；s10 内核级差分（原版 x86 与 HVX 目标，qemu-hexagon v67 / v68 / v73）。

## 结论范围与限制

见 `ledger.json` 的 `conditions`、`limitations`。要点：部分正确性；HVX 的 `xnn_*` wrapper 是库合同（差分测试证据，不是证明）；x86 一侧需要 `channels + 15` 字节、HVX 一侧需要 `channels + 127` 字节的可读余量（`XNN_OOB_READS`；`XNN_EXTRA_BYTES` 在 x86 是 16，在 Hexagon 是 128）；局部数组 `padded` 的 `aligned(16)` 由一条显式 `qcp_assume_aligned` 表达（`[VEKTO-M-local-aligned]`，用户 2026-11-20 已签字）；所有尺寸不超过 2^62；QCP 的 LP64 模型与 Hexagon 的 ILP32（`VEKTO-M-ilp32`）。
