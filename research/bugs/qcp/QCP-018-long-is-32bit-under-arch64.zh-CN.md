# QCP-018：`--arch=64` 下 `long` 仍按 4 字节处理（11-12，c11 发现）
- 现象：QCP 2.1.4 在 `--arch=64` 下对 `sizeof(long)`/`sizeof(unsigned long)` 生成的目标为 8，但内部 INT/UINT 大小为 4；以 `long` 声明的参数在调用处插入 `signed_last_nbits(x, 32)`。真实 RV64/AArch64 LP64 中 long 为 64 位。
- 后果：统一库 v1.6 的 4 个 RVV 跨步载入合同（stride 为 `long`）在 stride ≥ 2^31 时与硬件不符（2^32 → 0）。
- 证据：`build/e1-codex-20261111/c11-x32-transposec/work/REQUEST-INTRINSIC-v16.md`、`dev/abi/*.c`、`proof/coq/StrideAbi.v`、`runs/abi-v16-r1/`、`runs/abi-stride-v16-r1/`。
- 处理：库 v1.6.1 改用 64 位类型并加 lint 禁止裸 `long`。不对外报告。
