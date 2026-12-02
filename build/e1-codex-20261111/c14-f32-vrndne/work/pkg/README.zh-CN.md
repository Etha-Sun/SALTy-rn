# c14 / f32-vrndne：原版 NEON ↔ Bopt RVV

**MSG-06b 的 pkg-only 搬移复检已通过完整门禁 rc=0**，用时 1370.898 秒。312 项函数体义务、7 个最终模块、44 份 intrinsic 模型检查及合同/输出变异负控制全部通过。结论和前提不变，详情见 [REPORT.md](REPORT.md)。

只复制本目录，在副本 pkg 内执行（run-dir 必须为空）：

```sh
python3 proof/check.py --jobs 32 --run-dir ../run
```

结果保存在副本相邻的 `run/status.json`，应为 `rc=0, passed=true, partial=false, whole_kernel_verified=true`。生成文件和实际执行路径记录都在 run 下；包内存档不固定原工作目录。

包内资源由当前脚本位置推导的 PKG 定位：

- `impl/`：冻结 A/Bopt 原件。总门禁及差分入口核对 `ledger.json` 的 `frozen_sources_sha256`，不读取包外 work/impl。
- `proof/`、`spec.c`、`spec/`、`contracts/`：证明、调用方、实际比较器和共享库引用。
- `tools/scan_goal.py`、`difftest/generators/`：按既有固定哈希逐字打包的辅助输入；来源见 ledger 的 vendored_helpers，不从原 worker 目录加载。

统一 intrinsic v1.6、STANDARD 白名单以及已配置的 Coq/QCP、lowering、编译器和 QEMU 仍作为固定外部依赖，由 ledger 核对哈希。它们属于共享验证环境，不是包外私有 work/impl 或其他 worker 的辅助输入；本包不附带整个工具链，也不改写 intrinsic 合同。

有效输出的观察为数值相等或双方均为 NaN；输入数值允许全部 binary32。固定 VLEN=128/256/512，沿用 C-018 分离、原版参数断言、NEON 三个额外可读且值未定义的 float 单元和共享库 FP 环境，没有修复变体或新增数值条件。

所有新批处理配置 jobs=32；每个 coqc 有有限进程预算，通常最多 16 GiB，开发 wrapper 上限 32 GiB。不存在 Coq 战术级 timeout、新增公理或 Admitted 桩导入。有限硬件差分不代替 ISA 层完整证明。
