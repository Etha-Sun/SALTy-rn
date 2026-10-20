# native inverse 数学叶隔离

原 v3 的单步 non-NaN inverse 在固定模型/solver 下仍 timeout；独立官方 Z3 5.3.1 比较没有改善，现有 solver/model profile 保持原样。这里仅拆数学证明，不修改任何 C kernel、public spec、word-lane v4 冻结输入或模型。

三个 C 验证单元各只有一个 global lemma、只共享 `codec-logic.h` 中的逻辑声明和定义，**互不包含或假设其他叶的 lemma**：

- `value-roundtrip.c`：非NaN native值 encode 后 decode 保持数值及 sign，包括±0和±inf。
- `decode-injective.c`：两个合法uint32整数的 decode 非NaN且同值同sign时，原word相等；NaN没有此承诺。
- `encode-range.c`：native encoder 返回uint32范围；NaN也只要求range，不承诺sign/payload或任何编码双射。

若三叶全部实际通过，才能进一步组合证明原 inverse；当前不把任何未证叶当作模型公理或 caller 依赖。边界和 false 控制在第四独立验证单元，不假设三叶。

```sh
python3 experiments/kernel-wave3/f16-round/math-inverse-split-v1/run.py \
  /tmp/f16-math-split01 host01
```

四scope外层并行，每个WP32、goal30秒/1024MiB、scope admin120秒。脚本使用已固定模型3500文件和case-lock，前后核hash；三叶分别必须1/1，controls只能让精确 `math_wrong_false_ensures` 单条 unknown/timeout，其内部前提/RTE不能豁免，任何Failed/export/IPC错误都拒绝。raw、真实exit、所有pending、command和最终Z3/CVC5任务均保存。全部通过以前 `all_leaves_and_controls_accepted=false`。

四TU parser01已实际exit0。原 kernel 新净关闭数仍0；这不是完整codec/kernel准入。
