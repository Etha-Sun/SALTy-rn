# 统一 intrinsic 库 v1.6：RVV 部分（监督者 11-12 03:20Z）

你是统一 intrinsic 库的 RVV 维护者。工作目录 `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w32-intr-rvv-hvx/work` 是以前维护者（W31/W32）的目录，库源码在 `lib/` 下，发布版 v1.5 在 `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.5/`（只读，和你的 lib 源码一致）。先读 `DESIGN.md`、`REPORT*.md`、`/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/INTRINSICS-COMMON.zh-CN.md`、`/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/INTRINSICS-RULINGS.zh-CN.md`（裁定 1–26 必须遵守）。

E1 的 12 个 worker 都因库缺项停下了。请求在：`/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c{06,08,09,10,11,12,13,14,15,16,17,18}-*/work/REQUEST-INTRINSIC.md`。**只做其中 RVV 的项**（另一个维护者同时做另一 ISA，不要碰 `neon/`/`rvv/` 以外和另一 ISA 的文件，也不要改 `common/`、x86、HVX）。请求里名字写法不一（有无 `__riscv_` 前缀等），先去重，并核对 v1.5 里是否其实已有。

要求（和以前各版相同）：
- 每项给具名 Coq 语义、QCP 合同、逐比特差分测试（对照真实硬件语义：NEON 用 aarch64 qemu/clang，RVV 用 riscv64 qemu）；提供者前缀 qcp_p_；VLEN 128/256/512 三份合同都要有；未活跃尾部沿用库现有的任意尾部语义。
- 沿用库现有的数组 cell、内存 frame、资源归还约定；store 保留未写内存 frame。需要新策略就加进对应 strategies 文件并附可靠性证明。不加 Axiom，不弱化已有合同。
- 已有包的交叉核对不能被破坏；整个库门禁 `cd /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w32-intr-rvv-hvx/work/lib && python3 check.py --jobs 32` 必须 rc=0（--jobs 32）。
- 请求里有"建议语义"，但以硬件语义为准；如发现请求方的理解有误，在 REPORT 里写明。
- 能用生成器（如 rvv_ops.json / gen_rvv.py、neon 生成脚本）批量做的就批量做，节省时间。
- 不要中途停下等我；遇到确实无法定义的项（例如语义依赖未定义行为），记录到 `REPORT-v16.md` 的"未完成"一节，继续做其余项。
- 不要在 turn 结束前等后台任务：本次运行结束时 scope 会被杀掉，所以长任务要前台跑完。
- 内容检查：内存范围问题只做代码分析，用"可读范围"、"合同前提"、"差分测试"这类说法，不做保护页或崩溃实验。

交付：`REPORT-v16.md`（新增清单、每项对应请求方、差分测试规模、门禁命令和 rc、未完成项），门禁 rc=0 后停止。监督者会复检并发布 `intrinsics-v1.6`。

（本消息的启动提示里提到 ../E1-COMMON.zh-CN.md，你可以读其中"内容检查"一节；其余是给证明 worker 的规则，不适用于你。）
