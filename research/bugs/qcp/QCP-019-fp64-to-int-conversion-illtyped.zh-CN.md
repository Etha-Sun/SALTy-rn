# QCP-019：double → int 转换生成类型错误的目标（11-12，c09 发现）
- 现象：`int n = floor(...)`、`return x;`（x 为 double）、`(int)x` 等 fp64→int 转换，QCP 2.1.4 生成 `signed_last_nbits(retval, 32)`，其参数是 fp64 而函数只接受 Z，目标不能通过 Coq 类型检查（rc=1）。int→double 方向有模型。
- 证据：`build/e1-codex-20261111/c09-qs8-rdsum/work/pkg/proof/TOOL-BLOCKER.md`、`scratch/cast-v164-diagnostic-01/`。
- 处理：规则工具新增保持语义的 lowering 规则（见 DECISIONS 11-12）。不对外报告。
