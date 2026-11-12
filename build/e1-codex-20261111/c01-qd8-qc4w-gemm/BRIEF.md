# c01-qd8-qc4w-gemm：E1 qd8-f32-qc4w-gemm-minmax（难度：易）

先读 `../E1-COMMON.zh-CN.md`（共同要求，必须遵守），再开始。

## 复用图里的记录（E1-PROOF-REUSE-MAP）
| qd8-f32-qc4w-gemm-minmax | 与A相同 | 0/0 | 是（仅RVV；do→while兼容） | 0/15 | 可能有反例 | **medium** |

列含义：旧 NEON 相对 A 的状态 | 行/token 差异 | 旧 RVV 是否修复 | Bopt 用到的 intrinsic 在旧 RVV 中出现的个数 / 总数 | E1 预期 | 复用评级

## 旧包
- `build/qcp-kernel-framework/verification/qcp/verified/qd8-f32-qc4w-gemm-minmax/`

## 监督者提示
- 旧包的 NEON 源码就是原版 A（token 级完全一致），NEON 侧的证明结构和 `Qd8Phase/IntegerFold.v`（wrap32 点积与求和顺序无关）可以直接复用。主要工作在 Bopt 的 RVV 侧（旧 RVV 曾做 do→while 的兼容改写）。
- 旧 RVV 有过 NaN 钳位修复（`RVV-NaN-clamp-repaired`），E1 的 Bopt 是原样，可能出现 NaN 类差异，按 P-NaN 的决定处理。
- 推荐 effort：medium。
