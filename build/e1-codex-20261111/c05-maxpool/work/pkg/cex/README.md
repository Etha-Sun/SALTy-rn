# 第二阶段 a：原版 maxpool 执行门禁

`harness.c` 按目标架构直接 include `impl/` 的冻结 A/Bopt 函数体，无 C 改写、无 lowering、无 intrinsic 替代实现。A 的外围类型/params 布局对应原注释与固定 XNNPACK；`XNN_OOB_READS` 只是空的构建标注。bits 读写用 memcpy，输入/输出是实际 float 对象。

`cases.py` 生成 167 个确定用例，固定输入是 `cases.json`；`expected.json` 保存 28 种配置的原始 stdout，后续门禁必须从源码重新编译执行、逐字节比较，不允许自动更新。W14 cexrun 与 W22 kernel_run 提供配置/结果门禁结构；本轮新写 pooling 几何和缓冲区检查。

复跑命令（工作目录为 worker work/；run-dir 必须为空，限写 work/ 内）：

```sh
python3 cex/run.py --jobs 32 --run-dir runs/phase2a-03
```

全套执行检查成功时 **rc=3**：status 的 `execution_gate_passed=true`，`partial=true`、`passed=false`、`whole_kernel_verified=false`。失败 rc=1。rc=3 不表示反例失败，而是如实保持整核证明尚未完成。未来第二阶段 b 的 `proof/check.py` 可调用 `run_gate()`，完整证明的退出码由最终门禁判断。

- Zig 0.15.2，AArch64/RISC-V64 Linux musl 静态链接；`-O0`、`-O2`；`-fno-fast-math -ffp-contract=off`；不关闭 assert。
- QEMU 7.2 与 11.1.3：每个优化等级 A 两个版本各一次，B 每个版本 VLEN128/256/512 × tail-all-ones false/true。共 4 个 A 配置、24 个 B 配置，167×28=4676 个用例/配置执行观察。
- harness 启动检查 FPCR=0 或 frm=RNE；输出全部有效通道的十六进制位模式，检查输出之外的所有已分配数据、输出前后 guard/gap、指针表不变。不将 inactive tail 解释成固定值。
- 140 个非 NaN、独立输入/输出控制用例另外对照独立的有序 max/clamp bit oracle，包括 signed zero、Inf、subnormal、尾部、多像素、偏移和重叠输入窗口。这个 oracle 只用于测试，既不是 intrinsic 合同，也不是证明。
- 编译/QEMU 命令、rc、timeout、耗时、工具与源码 sha256 写入每轮 `status.json`，stdout/stderr 单独保存；编译 timeout=120s，QEMU timeout=180s，不自动重试或吞掉失败。并行配置保持 jobs=32，实际只有四个独立编译任务。
- `tools.json` 钉住五个二进制，run.py 在运行前校验；工具支持库/编译器分发树、OS/ABI 仍属执行环境，不将此执行证据冒充 ISA/编译器形式精化。

`--record-expected` 是一次性的显式 bootstrap，已在 `runs/phase2a-01` 使用；文件存在即拒绝覆盖，普通复跑绝不带该参数。`runs/phase2a-02` 是独立空目录的只读 expected 核对，未写期望值。详细结论见 `../REPORT.md`，L1 见 `REACHABILITY.md`；`phase2a-manifest.json` 绑定当前交付与两次运行。
