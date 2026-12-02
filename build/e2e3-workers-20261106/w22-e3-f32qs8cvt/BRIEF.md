# W22：E3-23 f32-qs8-vcvt NEON ↔ RVV

开始前读 `E3-COMMON.zh-CN.md` 和 `PROOF-GUIDE.zh-CN.md`。

## 配对
- A = `src/f32-qs8-vcvt/gen/f32-qs8-vcvt-neonv8-u32.c`，注册在 `unary-elementwise-config.c:2478`。
- B = `src/f32-qs8-vcvt/gen/f32-qs8-vcvt-rvv-u2v.c`，注册在 `:2532`。
- 参数用 `xnn_init_f32_qs8_cvt_scalar_params` 初始化，参数格式见 `struct xnn_f32_qs8_cvt_params`。

要先核对的分歧点：
- **舍入**：NEON 用 `vcvtnq_s32`（RNE，NaN 转成 0）；RVV 用 `vfcvt_x_f`，舍入方式由动态 FRM 决定。FRM 的环境前提按 COMMON 第 7 条写进 ledger，不要默默假定 RNE。
- **钳位与饱和**：NEON 先饱和窄化再加 zero point；RVV 先用 `vfmax`/`vfmin` 钳位，再做不饱和的 `vncvt`。源码注释里写着 "Clamp may not be necessary"，要核实。
- **NaN**：按推断，NEON 输出 zero point，RVV 输出 -128。
- **scale 与 zero_point 的取值域**：与 C-007 对照。

## 任务
1. **差分。**
   - 对单 lane 做 2^32 输入穷举，覆盖若干组 scale/zero_point，再测整核的各种长度和尾部。
   - RVV 在 qemu 上跑 VLEN 128/256/512。NEON 用 qemu-aarch64。
   - 不等价时按 L1–L3 定位最小反例（写进 `Cex.v`），原版"不等价"作为主结果保留。
   - 只有 XNNPACK 自己的契约能作依据时才加条件，所有条件标 `[VEKTO-C-候选]`。
2. **证明。**
   - **RVV 一侧现在就能做**：用仓库当前的规则工具，VLEN 128/256/512 整核。可参考 W06、W08、W14 的 RVV 单元。
   - **NEON 一侧注意 QCP 缺陷 B1。** 被调函数有按值结构体形参、调用处带 `/*@ where v=&x */` 时，被调函数 Require 的原子在调用后不会被消耗，VC 左端会自相矛盾（见 `w13-e3-vtanh/work/blockers/neon-byvalue-store/`）。这种情况下证出的 VC 不算数。NEON 的 X-C 由 W05 在 v1.12 实现。工具出来之前，先做 RVV 单元、lane 层和桥；NEON 单元等工具出来后，用工具输出生成。
   - W16（qs8-f32-vcvt NEON↔AVX2，方向相反）的 lane 库和 C-007 的写法可以参考。
3. **交付。** 标准同 E3-COMMON。包要自足，不引用包外路径。
