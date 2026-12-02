# W20 / E3-34 s8/u8-vclamp NEON u64 ↔ AVX2 u128 报告（中间版 1）

## 结论
**未完成（进行中）。** 阶段 1（契约核对 + 大规模差分）已完成，主结果：**原版 A≠B（XNN-001）**，且只在 `lo>hi` 时出现。证明（`proof/check.py`）尚未开始产出，没有 rc=0 结果。

## 契约核对
| 项 | NEON u64 (A) | AVX2 u128 (B) |
|---|---|---|
| 签名 | `(size_t batch, const T* input, T* output, const struct xnn_{s8,u8}_minmax_params* params)` | 同 |
| batch 单位 | 字节（=元素数，sizeof(T)=1），`batch!=0` | 同 |
| params | `scalar.min/max`，s8 为 `int32_t`，u8 为 `uint32_t`，两侧都截断成 8 位（差分 mode 2 用随机 32 位 pattern 验证两侧截断一致） | 同 |
| 越界读 | `XNN_OOB_READS`；最多读 `batch+7` 字节 | `XNN_OOB_READS`；尾部整 16 字节加载，最多读 `batch+15` 字节（x86 `XNN_EXTRA_BYTES=16`） |
| 对齐 | 无要求 | 无要求（`loadu/storeu`） |
| 写 | 恰好 `batch` 字节 | 恰好 `batch` 字节（尾部用 `unaligned_store_u32/u16` + 单字节写） |

输入可读长度条件（C-011/C-015 风格）：`N ≥ batch+15`，将在 `spec.c` 里以 `[VEKTO-C-候选]` 标记。

impl sha256：
- s8-neon `dfe6a1e1…a11`、s8-avx2 `433419cc…cf`、u8-neon `b9b06d53…c97`、u8-avx2 `1b98f9ac…37`、`unaligned.h` `87614bc5…c6`（全文见 `impl/` 与后续 `ledger.json`）。

## 差分（原版，逐字节同 impl/）
- 装置：`difftest/exh_dt.c` + `difftest/run.py`；NEON = zig cc aarch64-musl + qemu-aarch64-static，AVX2 = 本机 gcc -O2 -mavx2。输入末尾设 guard page（输入恰好 `b+15` 字节可读，输出恰好 `b` 字节可写，并检查输出之前的 canary）。
- 范围（每种类型 40,663,040 例）：
  - mode 0/1：batch 1..300，全部 256×256 个 (lo,hi)（mode 0 随机输入，mode 1 `x_i=(i+c)&255`）；
  - mode 2：batch 1..300，随机 32 位 params（4096 例/batch）；
  - mode 3：batch 301–340、381–390、500–520、1000–1030 与 2047/2048/2049/4096/4097/4111/8192/8193（1024 例/batch，含 lo>hi）。
- 命令：`python3 difftest/run.py --jobs 48`，rc=0，结果 `difftest/result.json`，日志 `logs/difftest-full.log`。
- 结果：

| | s8 | u8 |
|---|---|---|
| 用例 | 40,663,040 | 40,663,040 |
| A≠B | 8,640,263 | 19,966,043 |
| 其中 lo≤hi | **0** | **0** |
| lo>hi 用例 | 20,238,001 | 20,238,002 |
| 位置相关模型/参考/guard 检查失败 | 0 | 0 |
| 最小反例 | batch=64, lo=-127, hi=-128 | batch=1, lo=1, hi=0 |

- 位置相关模型（两侧均 0 偏差）：MM(x)=min(max(x,lo),hi)，mM(x)=max(min(x,hi),lo)。A：下标 `<64·⌊b/64⌋` 用 MM，其余 mM；B-s8：`<128·⌊b/128⌋` 用 MM，其余 mM；B-u8：全部 MM。lo≤hi 时 MM=mM，两侧都等于参考实现。

## L1 分析（`lo>hi`）
- `xnn_init_qs8_clamp_scalar_params`/`xnn_qs8_quantize` 的 clamp 参数由浮点边界经 8 位范围裁剪与单调量化得到，有序浮点边界给出有序整数边界；但独立的 vclamp 路径 XNNPACK 本身不拒绝 `lo>hi`。因此 **原版不等价是主结果**；`lo≤hi` 只作为 `[VEKTO-C-候选]` 条件，交监督者审核。
- 修复版（只改尾部顺序）另计，不是本包的主结果。

## 下一步
1. x86 s8：由工具输出（`dev/tool/x86s8/`，v1.10 X-C）生成带注解单元，写共享 x86 合同库 + Coq 模型 + 对真实 intrinsic 的差分，QCP 探测后逐 VC 证明。
2. NEON：等 NEON X-C（W05）；现有 `dev/tool/neons8/` 为未改动版本，不可用于证明。
3. Coq：`spec/observation.v`、`spec.c`、桥（位置相关模型，lo≤hi 下 A=B；lo>hi 反例实例）、非空见证、`ledger.json`、`proof/check.py`。
4. u8 参数化复用。

## 重试/问题
- 首次全量差分用 `nohup &` 启动，调用返回时被杀，改 `run_in_background` 后正常完成。
