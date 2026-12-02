# qs8-rdsum E1 条件等价证明包

目标是冻结原版 A 与冻结原版 Bopt 在 C-005、C-018 和合同所列精确可读范围下的 C-level QCP 条件等价，覆盖 RVV VLEN 128/256/512。A、Bopt 均未修改。C-005 包含 rows≤2^24 及每通道初值的有符号32位累加边界；C-018 要求输入输出不重叠。完整前提见 spec.c 与 spec/coq。

包内固定规则工具 v1.21.0；统一库 v1.6.7、QCP/Coq、Zig/QEMU 与 XNNPACK 依据按 ledger.json 的相对路径和 SHA256 校验。NEON 经过原生 R53、证明前端预处理、X-C；批次数使用库的 qcp_floor_u64 合同。qcpo_vextq_s32 的二输入规格从发布头逐字重新声明，以选择正确重载；全部合同与签名均作逐字比较和变异检查。

只需复制本目录。在已配置仓库之外运行时指定工具环境：

```sh
VEKTO_REPO=/path/to/provisioned/lean python3 proof/check.py --jobs 32 --run-dir /path/to/empty/run
```

run 目录必须为空。只有源文件哈希、原版与 lowering 差分、域外反例、统一库检查、完整 C 函数体 VC_Correct、STANDARD 假设白名单、B1、调用闭包及入口连接全部通过，才返回0。每次运行的完整命令、日志、目标与冷编译结果保存在 run 中；其 status.json 是该次验证结果。ledger 与源证明清单是固定输入，不继承历史成功记录。

proof/checked/neon/ 保存原版 NEON 690 个接口字段的源证明；proof/checked/rvv128/ 保存供三种 VLEN 重新编译的 RVV 源证明。门禁重新生成实际 VC，并按完整模块类型核对，不把独立数学模型当作 C-body 证明。

被否决的 A_fixed-rows 及相关文件仅供历史追溯，正式验证不使用它们。原版 rows=2^31、A=0/Bopt=1 的直接调用差异作为 C-005 域外反例保留。默认 XNNPACK AArch64 dispatch 为 u32，不能据此宣称默认 operator 已触发该差异。

数学结果依赖 QCP C 模型及共享 intrinsic 合同；QEMU 差分为有限测试证据。本包不声称一般硬件 VLEN、无条件 ISA 正确性或终止性，也没有测量性能。
