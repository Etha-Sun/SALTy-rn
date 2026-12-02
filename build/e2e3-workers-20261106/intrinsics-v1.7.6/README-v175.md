# intrinsics v1.7.5

完整复制监督者发布的 v1.7.4，再追加一个 NEON provider：

| 合同 | 模型 | 形状与证据 |
|---|---|---|
| `qcpo_vreinterpretq_u16_s16(uint16x8_t *r, const int16x8_t *a)` | `n_vreinterpretq_u16_s16 := map1 8 w16` | 输入/输出各 8 个 unsigned-short 位模式 cell；输入保持、输出独立 undef。长度引理、与反方向共享位模型的引理、QCP caller；8,328 用例、66,624 lane，覆盖全部 65,536 种 lane 位模式，另加轮换边界和随机输入。两版 QEMU bit-exact 比较、逐位翻转负对照。 |

[Arm ACLE](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html#reinterpret-casts) 将该入口列为 `NOP`：同一个 128-bit 寄存器的位视图，不执行数值转换，也不解释/quiet NaN。合同以与既有反方向相同的 `w16` 模型表示。

完整门禁：

```sh
python3 check.py --jobs 32 --run-dir <empty-directory>
```

新门禁首先检查 v1.7.4 的全部旧合同逐字节不变，再在 run 目录恢复其原始文件快照、调用原封不动的 v1.7.4 门禁，现场重跑三个 RVV VLEN 的模型/差分/负对照。随后编译新模型和引理，检查新 caller，执行新 NEON 差分及负对照。NEON 向量宽度固定为 128 bit；它的语义不依赖 RVV VLEN，三个 profile 为集成检查。

旧入口脚本保存在 `baseline-v174/check.py`；旧头和旧模型为新文件的逐字节前缀，其他旧文件不改。`baseline-v174/files.json` 保留整个发布基线身份，包含历史文件，复制包时不能过滤掉历史 .pyc。新清单为 `MANIFEST-v175.json` / `SHA256SUMS-v175`。`--stage additive` 为开发用部分运行，固定 rc=3；只有完整门禁可 rc=0。

结果见每次 run 的 `status.json`、`baseline-v174-comparison.json`、`coverage-v175.json`，以及 `v174-run/` 中本次现场生成的原版回归证据。包内 `evidence-v175/` 仅存交付快照，后续门禁不读取它。没有新增公理、kernel 修改或规格缩域。本库证据不等于 kernel 整核等价性证明。
