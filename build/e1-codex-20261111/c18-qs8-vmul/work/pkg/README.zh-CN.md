# qs8-vmul：严格不等价与条件 ±1 观察关系

冻结原版在 `a=b=1、scale=0.5、output_zero_point=1` 时产生 NEON 1、RVV 2。QEMU 已复现；L1 依据与 dispatch 边界见 [cex/L1.zh-CN.md](cex/L1.zh-CN.md)。严格比较是主结果，没有修改内核；±1 另列为 [VEKTO-R-候选]。

运行 `python3 proof/check.py --jobs 32 --run-dir <空目录>`。入口从源重新生成并检查所有证据，包括两侧完整函数体的公共功能模型合同、RVV 三种 VLEN、比较器、功能观察包装层、合同一致与变异测试、原版/降低后差分、intrinsic 硬件差分和假设白名单。工具 v1.18 原样固定在包内；统一 intrinsic 合同引用 ledger 钉住的只读 v1.6。

两输入只读资源使用同一个 RDMap，允许完全或部分重叠。输出与输入/参数分离，标 [VEKTO-C-018]。`spec.c` 保留严格目标；`spec-observe.c` 的合同准确描述比较器返回值与两侧功能模型的关系。

`ModelTolerance.v` 的单 lane 和 RDMap 列表定理已闭合全部 binary32 舍入与饱和分支；`spec-tolerance.c` 将它连接到实际输出资源，参数域单列为 [VEKTO-C-候选]。依据见 `cex/TOLERANCE-DOMAIN.zh-CN.md`。严格公共域仍允许任意 binary32 scale 和 signed16 输出零点。

总入口只有在全部新生成接口、差分复跑、合同门禁和假设审计通过时才返回 `rc=0、partial=false`。这表示严格反例及条件容差关系均检查完成，不表示原版严格等价。B1 的自动扫描范围与手工区间论证见 `proof/B1-AUDIT.zh-CN.md`；纯前提与只读堆存在见证见 `ReadWitness.v`。
