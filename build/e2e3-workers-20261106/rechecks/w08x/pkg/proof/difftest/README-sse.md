# SSE 内建函数契约的差分测试 (faithfulness evidence, 不是证明)

目标: `xnn_f32_ibilinear_ukernel__sse_u8` 用到的 11 个 intrinsic 的契约 (`shim/x86/decls.h`) 里出现的 Coq 命名函数
`sse_add_lanes, sse_sub_lanes, sse_mul_lanes, sse_unpacklo_lanes, sse_movelh_lanes, sse_movehl_lanes,
sse_loadu_lanes, sse_loadl_lanes, sse_storeu_vals, sse_storel_vals, sse_store_ss_vals` (+ `ib_write`),
与真实 x86 指令逐位一致。这些函数在 `shim/x86/SseLanes.v`。

## 文件
- `proof/difftest/sse_dt.c`: 真实 intrinsics 测试程序 (`_mm_add_ps` ... `_mm_store_ss`), 启动时设置 MXCSR 并读回
  (默认 0x1f80 = RNE、异常屏蔽、DAZ/FTZ 关闭), 打印观测到的行为。
- `proof/lib/sse_difftest.py`: `run_sse_difftest(pkg, run, flags, execute, seeds)` (check.py 钩子); 单独运行
  `python3 proof/lib/sse_difftest.py --run-dir <dir> [--seeds 1 2] [--no-control]` (需在 `.local/qcp/env-exec.sh` 环境内)。
  日志写到 `logs/ssedt-*`。

## 方法
1. gcc 本机编译 (`-O1 -msse2 -mno-fma -ffp-contract=off`), 本机直接运行 (CPU 为 x86-64)。
2. Coq 侧: 用 `Compute` 对同样输入求值命名函数 (Flocq binary32, round-to-nearest-even), 逐位比较; 模型结果为 NaN 的 lane
   只要求硬件也是某个 NaN (不比 payload/符号), 其余逐位相同 (含 ±0)。每类指令的最少用例数见 `MIN_RECORDS`
   (加/减/乘各 >= 5000, 其余 >= 1000/3000), 少于下限则门禁失败。
3. 负控制 (必须被检出): 减法操作数互换、加/乘向零舍入、loadu 偏移一位、storeu 偏移 +1、movelh 与 movehl 互换、
   unpacklo 换成 movelh; 以及真实硬件 MXCSR = RZ、DAZ+FTZ 对 RNE 模型。
4. 存储类 (storeu / storel / store_ss) 比较整个目标数组 (含前后 guard 单元), 证明"只写被存的 lane, 其余不变"。

注意: `_mm_storel_pi` 写且只写低两个 lane; `_mm_store_ss` 写且只写 lane 0。
