# qu8-f32-vcvt 旧 seed 的替代证明实验

本目录未收录。qu8-f32-vcvt 在基线已经以 `verified/qu8-f32-vcvt` 的
994/994 结果收录；本轮误选更旧 seed。这里的候选不增加 kernel 数量。
多余 canonical01 已行政停止，记录见 administrative-stop.json；不是证明失败。
以下为创建当时的打包说明，仅保留来源，不再执行其中的准入计划。

# qu8-f32-vcvt v3 待准入候选包

**这是待准入候选，不是 verified manifest 已接受条目。** 放在最终目录只为在固定最终路径运行 fresh canonical 检查。当前 manifest 的 16 项不作改动。

普通 C、shim、public spec、integer.driver、interface 和 unit 从原 frozen 对应源逐字复制；单一 proof.patch 为 v3，SHA `28a24ec2b319db26c4b9aaa707ccb94c3853beac046ac50645d24d8be2b1c61b`。原 tools/checker/generator 路径保留；模型 lock 与排序 launcher 保留 `experiments/kernel-wave3/audit/qu8-v3-official/` 的被 pin 路径，不复制 launcher 后改层级。

从仓库根创建新最终候选目录：

```sh
python3 experiments/kernel-wave3/package-staging/qu8-f32-vcvt/build_package.py verified/qu8-f32-vcvt-v3
```

脚本验证所有 frozen 输入后仅创建新目录，目标已存在时拒绝且不覆盖。可指定另一个全新的 verified/ 子目录；manifest 与其他包均不修改。脚本输出该最终目录的 frozen hash。frozen 内的普通源与 proof 路径按实际目标生成，因此最终路径创建后不再搬迁。

准入仍要求候选 v3 全量、独立原 checker 全量、最终目录 fresh canonical 全量三轮实际结果闭包，以及相应 model controls、调用闭包、模型/源输入不变检查。来源与窄范围证据见 `experiments/kernel-wave3/f16-round/qu8-v3-independent-review.json`；旧 v1 full 为 896/897，v2 malformed 是保留的包装失败，均不得冒称 v3 整核通过。通过全部审查后才可由 root 更新准入记录。
