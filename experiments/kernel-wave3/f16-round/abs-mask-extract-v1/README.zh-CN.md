# 当前f16模型中的纯整数abs mask闭包

`diagnostics/host01` 实际31/33，33.378秒：31个正义务全过，两个预期负控 `wrong_false_ensures`、`wrong_keep_nan_sign_ensures` 均timeout。真实exit0、execution errors为空，全部输入前后hash一致。root独立复验若另跑需单独记录，不能把这里的候选运行当独审。

这里从已冻结round源码抽取3个纯int helper及其真实body/contracts：mask等于左移截断再右移、移位等于按最高位减2^31、组合得到mask算术表达式。第一叶保留正常 `Wp.bitwised` 的32位拆分策略（solver预算由原5秒设为30秒）。实际C `extracted_abs_word` 通过checked ghost调用取得算术关系，再执行有界减法，证明所有uint32输入的输出等于 `u&0x7fffffff`。NaN字0xffc12345清sign得到0x7fc12345作为正控，错误保留原sign必须拒绝。

抽取来源/原始文件hash见 `provenance.json`。没有借用round绿色计数；3个helper body、内部调用前提、实际C body、caller连接、RTE与终止均在当前固定的 `f16-native32-fabs-v1` 3500文件模型中重新检查。此处未调用native FP codec或libc fabsf，也未证明native浮点abs观察关系。没有公理、assume、未证明helper或新增公开前提。

```sh
python3 experiments/kernel-wave3/f16-round/abs-mask-extract-v1/run.py \
  /tmp/f16-abs-mask-host02 host02
```

runner必须新/tmp及新diagnostics名，WP32、goal30秒/1024MiB、admin180秒，独立可写session，严格精确负控gate与输入前后hash。源码/runner/case-lock自host01后冻结。

它是独立新C函数/私有证明片段的局部闭包，不是原shim proof-only修复，不修改raw v4、kernel/public spec或模型，也不算完整codec/kernel。原kernel新净关闭数为0。
