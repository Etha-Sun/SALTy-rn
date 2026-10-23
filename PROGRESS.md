# Kernel 验证进度

完整验证通过：**5/40**。依据：[verified 清单](verification/qcp/verified/manifest.json)。

- f32-vadd
- f32-vsub
- f32-vmul
- f32-vdiv
- f32-vmulc

这里指公开契约和指定 C-shim 模型下的部分正确性；不包含真实 ISA 对应或完整终止性。

## 当前工作

- **VLReLU**：RVV 函数本身已证明；NEON 函数和最终两侧等价验收还在进行。
- **vmin、vmax**：已直接修复 RVV 实现，沿用此前 Frama-C 的修复。各 275 个回归样本通过；正在证明修复后的完整等价性。
- **复数乘法 vcmul**：单独的乘法、加减法等小函数已验证，回归通过；完整 kernel 还在处理。

修复与原反例：[vmin PR #3](https://github.com/Etha-Sun/SALTy-rn/pull/3)、[vmax PR #4](https://github.com/Etha-Sun/SALTy-rn/pull/4)。

## 大进展（2026-10-22，洛杉矶）

- 独立登录成功；已有 VADD 的完整证明和测试重放通过。
- VLReLU 的位转换、NEON 和 RVV 底层函数证明通过；完整 kernel 尚未完成。
- 按用户要求修复 min/max 的 impl，保留修复记录和原反例，PR #3、#4 已更新。
- VLReLU 两侧的工具卡点已解决，原始代码现都可进入完整证明检查。
- 复数乘法的小函数验证通过，完整 kernel 验证继续进行。
- 按用户要求，VLReLU、复数乘法、min/max 修复版分三路并行证明。
- VLReLU 的 RVV 函数证明通过，NEON 和整案统一验收继续进行。

**小函数验证通过，只代表“零件”通过；完整 kernel 还要单独验收。只有完整验收通过，才增加上方数量。**

工作树：`qcp-simple-kernels`；分支：`codex/worker-simple-kernels`。GEMM 等其他 worker 的工作保持原样。
环境重放证据：[checkpoint.json](.build/simple-kernels-bootstrap/checkpoint.json)。
