这是原 round v6 的 proof-only 增量，不是整核准入。

普通 C 的 5609 个预处理 token 与原版完全一致，公开 spec.h 字节不变；固定 native32-direct 模型的 3418 个输入文件保持不变。完整 proof.patch 可由 plain 重建，prepare.py 使用 GNU patch --fuzz=0、canonical assert 位置恢复及逐文件/Clang token 审计。case-freeze.json 固定输入与实际 canonical 输出。

本次先取得 exact goal：原 proof_output_range requires_5_part4 实际是 value-prefix 关系，并非指针有效性。诊断材料见 ../../diagnostic-packets/round-output-range-v2，直接读取 Wpo.compute 的目标、内部函数名和依赖元数据；源码/模型锁和原 SMT 都保留。选定 forall 在 i-offset 处的真实实例后，原四个失败分支已局部闭合。

v10 同快照检查结果：

- caller/cast：20/20，包含 range 值前提、store-join 两组前提，以及新增的已检查 size_t offset 转换 cut。
- 实际 proof_store_join、proof_output_range 本体：14/14。
- 全局引理：14/14。
- 控制：4/6；只有精确 false 与任意值相等两个负控未证。负控 timeout 不是模型一致性定理。

所有新增实例的原 guard 和子目标均保留。store-join 本体的两条 lane forall 分别实例化，然后由已检查的 same_float/value 引理组合。匹配器使用两种加法项朝向的明确模式；v8 未匹配的失败材料保留，不能把它称作算法错误。没有新 helper、公理、assume 或外借未证新前提。

这些是选定局部接口结果。输入 lane 数值证明、旧内存 frame、codec/abs 以及更上游的调用仍以完整范围结果为准，不从局部绿色推导整核正确。本次独立重建后的 canonical 79 函数完整 scope 已完成：1598/1715，117 待证，696.27 秒。见 diagnostics/root-full01，inputs_unchanged=true。旧完整结果1580/1710（130待证）属于 v6；逐goal-ID比较和重命名清单见full-comparison.json，不将局部结果与完整结果相加。运行中部分CVC5返回Failure，属于未证求解尝试，保留stdout和117项真实债务，不宣称完整验证。

可重建、重放：

```sh
python3 experiments/kernel-wave3/f16-round/round-range-v10/prepare.py NEW_DIRECTORY
python3 experiments/kernel-wave3/f16-round/round-range-v10/full.py closure NEW_RUN --build BUILD_NAME --budget 1800 --par 128
```

BUILD_NAME 对应本目录 .build/BUILD_NAME；输出目录须为新目录。局部 runner 的 source 固定 prepare01，完整 runner 的 source 由 --build 明确指定。
