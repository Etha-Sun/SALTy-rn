# sqrt v37 冻结候选

本候选冻结原普通 C、原公开 spec、恢复的独立 native32-direct 模型，只添加 checked 注释/ghost 证明。proof SHA256：`d30d7c476081cc50977a9d6319ce4ef7e8a221d00b7bf0329e0267559d3aab6d`。`freeze.json` 固定 proof、input lock、prepare/runner 的 hash；不修改这四份文件。lock/freeze 中的状态文字保留创建时状态，最终结果以 review 和各 scope 的原始 raw/status 为准。独立模型的实际 3418 个文件在每次求解前后逐项核对。

相对 v26 的新连接包含 batch/total 转换归一化 cut、实际 RVV 输入传递 helper、尾部旧值两 cut、实际前缀扩展 helper 和调用，以及尾部精确点实例。相对 v34，再为三处 NEON 全称断言提供精确点实例和 checked 条件切分。全称 guard 并未省略；策略中的 `_` 仅用于匹配原 guard，实际选中的 H 和实例点 I 原样保留在 Wp.instance 的 checked 子目标中。

新策略实际记录可见 `review.json`：`sqrt_two_prefix` 由 1 个 split、2 个 CVC5 叶子闭合；`sqrt_neon_total` 由 4 个 tactic、5 个叶子闭合（Qed 2、CVC5 3）。注意 `SqrtTotalOuter` 首次实际选择已有 `to_uint64(4*n)!=0` 前提而非 batch 分支，之后才切分 `bit_test(batch,2)`、实例化尾部当前内存上的前缀 forall，并在另一孩子切分真实 `batch!=0`。每个实际选择和子树均保留；策略名不构成验证证据。

截至本记录，新 helper body 22/22、全局引理 8/8、正反控制 4/6 合格。两项反控制（false、任意两 float 同值）均未证。完整主函数 `main-full-v37` 最终 **244/245**（631.734 秒），唯一 pending 为 `sqrt_harness_all`；不能把此前不同版本的局部结果合算为完整通过数。原 scalar `sqrt_ieee_value` 后件仍保留；主函数全绿也不意味着整核已准入。

在 sqrt 目录重建：

```sh
python3 prepare_cases_candidate.py --name root-v37-unique
```

求解从显式外层 bwrap 启动（`SQRT_DIR` 是 sqrt 绝对路径）：

```sh
bwrap --ro-bind / / --bind /tmp /tmp --bind "$SQRT_DIR" "$SQRT_DIR" \
  --dev /dev --proc /proc --unshare-net --chdir "$SQRT_DIR" \
  python3 run_cases_candidate.py --already-in-bwrap \
  --build root-v37-unique --name root-v37-main-unique \
  --scope main --budget 1800 --par 128
```

同命令用新 name 分别选择 `new-helpers`（300 秒/par16）、`globals`（180 秒/par8）、`controls`（180 秒/par8）。完整主函数通过后，独立复验可选择 `closure`（1800 秒/par128）；本记录尚未声称该完整 scope 通过。单 prover 始终 30 秒/1024 MiB，超行政预算终止整个进程组。

prepare 从原 frozen manifest 零 fuzz 重建，原 checker 恢复 assert 位置后核对 raw token、4316 Clang token 与原 spec。后端声明跳过的 alignment/indirect-call RTE 和 inline statement contracts 不能当作已检查；实际 body、生成的 RTE、loop variant、callpre 和 frame 则以 raw 覆盖为准。原 f32_sqrt 没有额外独立函数级 terminates 目标，不能声称已补该独立目标。
