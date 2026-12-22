# v1.22.0 验收记录（监督者，2026-11-14）
- 来源：`build/e2e3-workers-20261106/w41-e2-tool/work/`（Sonnet worker w41），diff `tool-v1.22.0.diff` 用 `git apply` 合入，合入后 `tools/rvv_ptr_lower/` 与 worker 副本逐文件相同（仅 `__pycache__` 差异）。
- 新规则 R54–R57（缺省开）、R58（`--do-while-normalise`，缺省关；用户 11-14 批准的 do-while 通用绕法）。语义论证见 README 末尾 "v1.22" 节。
- worker 证据：584/584 夹具；基线 v1.21.0 514 例；175 个已记录输入的逐字节回归：已接受输入的输出全部不变，3 个"旧拒绝→新接受"均不属于已批准包；24 个变异全部被抓住；R58 在 W08 pK6 与 w26 bh 形态最小例上把 QCP SIGSEGV 变为 rc=0。
- 监督者复跑：全量夹具 `python3 -I rule_tests.py --out /tmp/rt122`（结果见 DECISIONS 11-14）。
- `acceptance-pins.json` 已更新 `rvv_ptr_lower.py`、`rule_tests.py`、`rule_tests_v111d.py`，新增 `rule_tests_v122.py`。`check_v121.py` 是 R53 的验收脚本，钉 v1.21 的哈希，保留为历史记录，不适用于 v1.22。
