# c33：统一 RVV 库缺项请求

目标只读库：`build/e2e3-workers-20261106/intrinsics-v1.7.3/`。
MANIFEST-v173.json SHA256：`aaec895034abbae96dab3a4edc7fddcbf5a40987087d2ccc7143f0e6cb6bc276`。

以下是供库维护者审查的语义建议，不是本包新增合同或已证明结果。

## 1. 缺少 signed int16 → binary32 加宽转换

原生名字：`__riscv_vfwcvt_f_x_v_f32m8`。
指针形式预计名字：`qcp_p_vfwcvt_f_x_v_f32m8`。
使用位置：`impl/qs8-f32-vcvt.Bopt-rvv.c` 中 vy1、vy2 的初始化（见 evidence 中实际行号）。

三个 VLEN 的 rvv_contracts_vlen*.h 都没有该声明，rvv/ 中也没有 vfwcvt 模型。相近的 `qcp_p_vfcvt_f_x_v_f32m8` 输入是 vint32m8_t，不能替代 vint16m4_t 的加宽转换。

建议按统一库表示：输入 vint16m4_t 为 unsigned-short 位模式数组，输出 vfloat32m8_t 为 unsigned-int binary32 位模式数组，容量 N=VLEN/4，即 32/64/128。活跃 lane j 为输入 16 位二补码的有符号解释转换成 binary32 的确切位模式；所有 int16 都可精确表示。保留输入，输出尾部沿用库的存在列表语义；0≤vl≤N，vl=0 合法。需提供库的 Coq 具名模型、头文件、差分与适用门禁证据。

## 2. 已有 vsetvl_e8m2 合同不支持原版必需的 AVL=0

Bopt 原版第二次调用为 `__riscv_vsetvl_e8m2(batch - vl1)`。例如 batch=1 时 vl1=1，故 AVL=0。三个 header 中现有合同 Require 为 `0 < avl`，不覆盖此调用。这不是可以增加 kernel 输入前提排除的孤立情况：任何最后一块都可能发生。

建议库提供允许 AVL=0 的合同与相应 vsl_ok 模型支持：AVL=0 返回 0；AVL>0 保持现有、由全称 vf 参数化的 vsetvl 关系；不得将 vf 变成公理。原版转换/加载/存储还需要合法 vl=0，与第 1 项一并检查。不能把第二次调用手改为条件调用，也不能缩小 batch 域。

## 处理状态

按 E1-BATCH-NSV 第 3.4 条和 E1-COMMON 的强制统一库要求，当前停止，等待监督者补库。未定义私有 intrinsic 合同，未修改 A/Bopt，未引入公理，未启动 QCP/Coq 或宣称证明通过。

## 2026-11-29：v1.7.4 解除本请求

MSG-LIB174 指定的新版本已提供 `qcp_p_vfwcvt_f_x_v_f32m8` 和 `rvv_avl0_contracts_vlen*.h`，三个 VLEN 已逐项核对，开始继续整核工作。上文“当前停止”仅为上一轮状态。
