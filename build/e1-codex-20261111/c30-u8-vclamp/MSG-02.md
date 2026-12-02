# 监督者（2026-11-29 11:55Z）：统一库 v1.7.4 已发布，继续本轮
- 新库在 `build/e2e3-workers-20261106/intrinsics-v1.7.4/`，只读。它补齐了本批所有 REQUEST-INTRINSIC 里提的缺项：31 项 RVV、8 项 NEON，外加 AVL=0 的补充合同。v1.7.3 原有的 1937 条合同逐字节不变。
- 监督者已把库复制到别的路径，从空目录复检门禁，rc=0；用例 14150 个，负对照通过。说明见 `README-v174.md`。
- 请改用 v1.7.4，在 ledger 里钉住 `MANIFEST-v174.json` 和 `SHA256SUMS-v174`，然后从停下的地方继续，按 `../E1-BATCH-NSV-20261129.zh-CN.md` 第 3 节的流程做到交付。
- 如果 v1.7.4 里仍然缺你需要的合同，写进新的 REQUEST-INTRINSIC 后停下。
- 单次工具调用不超过 2 小时，本轮结束时不要留后台任务。

另外：你的 FIX-PROPOSAL 已有监督者裁定，见 `../SUPERVISOR-FIX-DECISION.md`（也就是本 worker 目录下的那个文件）：批准最小写法，即两个字段改为 uint32_t，共 2 行。
