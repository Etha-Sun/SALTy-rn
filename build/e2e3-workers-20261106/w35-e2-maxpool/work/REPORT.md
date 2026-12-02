# W35 REPORT：E2-13 s8-maxpool / u8-maxpool（9p），x86 → RVV + HVX

## 第 12 轮（2026-11-22）—— HVX 两个包就绪（规则工具 v1.23.8，`[VEKTO-M-ilp32]` 已签字）

**结论：包就绪（待监督者做搬移后复检和一次不分段的整跑）。** `pkg/maxpool-s8-hvx/`、`pkg/maxpool-u8-hvx/`：钉住的规则工具换成仓库 v1.23.8（`rvv_ptr_lower.py` sha256 `fad8f2d0…5620c`），HVX 命令行 `--isa hvx --alpha-rename-shadowed --u64-conv-provider --lp64-view`（`proof/check.py` 的 s1 与 `ledger.json::lowering.hvx.flags` 是同一串）；上一轮唯一失败的 s2 现在通过。分段运行（`--stages`，退出码 3 = partial，不是通过）每个包 283 + 7 条门禁，**0 失败**。一次不分段整跑预计约 1.6 h（s0–s8、s10 约 0.5 h + s9 约 1.1 h，宿主负载 300–600 时），超过我的 1.5 h 约定，按指示交监督者跑（命令见下）；我没有留下任何后台任务。

**做了什么（相对第 11 轮）：**
1. 删除 `dev/hvx/gen_hvx_kernel.py` 里的 DEV ONLY 替换，改为读 `tool-run/hvx2/{s8,u8}`（v1.23.8，`--lp64-view`，各 229 条改写，0 拒绝）。新工具输出等于「旧输出 + 当时的开发期替换」（`scratch/cmp_lowered_hvx.py` 逐字节核对），且去掉替换后生成的单元 `kernel.c` 与证明时的单元逐字节相同（`cmp`），所以所有 Qed 证明和 goal 不变，不需要重证。
2. `scratch/build_pkg_hvx.py {s8|u8}` 重新生成两个包：工具取自仓库（断言 sha256），`HFL` 加 `--lp64-view`，lowered 输出由钉住的工具重生成；`check_template_hvx.py` 的 s1 新增门禁：工具结果 JSON 带 `lp64_view`（`enabled: true`、`condition: VEKTO-M-ilp32`）、无拒绝、版本与钉住一致。
3. 两个包的 `ledger.json` 的 conditions 与 limitations 原样引用 `[VEKTO-M-ilp32]`（用户 11-22 签字，条文来自 `CONDITIONS.zh-CN.md`），包括两点未覆盖：(1) 32 位回绕本身的行为；(2) 指针数组（maxpool 的间接指针数组与 `input_increment`）按 8 字节建模、真机 4 字节。`spec.c` 注释和 README 也写了这条。
4. **w41 的限制，已核实：** 两个 kernel 里唯一被 `--lp64-view` 改写的转换是 `for (ptrdiff_t k = (ptrdiff_t) kernel_elements - 9; k > 0; k -= 9)`（`grep` 全部 `(ptrdiff_t|long long|int64_t|long|intptr_t)` 强转只有这一处，两个目标一样）。它是赋给 `k` 的初始化，之后循环只对 `k` 减 9 并比较，没有别的运算形状；严格说强转后紧跟一次减法再赋值，`kernel_elements ≥ 2^31` 时 32 位与 64 位结果可能不同，这一点由 `[VEKTO-M-ilp32]` 的 (1) 承担，已写进 `limitations`。工具 JSON 里 `r66_rewrites_relying_on_it: 2`（同一个强转的两条编辑记录：第 130 行的 `(ptrdiff_t) ` 替换与结尾的 `)`，已在 lowering JSON 核实）。

**命令、退出码、运行目录（都在 `work/` 下，离仓库根 5 层）：**
- `cd pkg/maxpool-s8-hvx && python3 proof/check.py --jobs 32 --run-dir ../../hv2-s8a --stages s0,s1,s2,s3,s4,s5,s6,s7,s8,s10`：rc=3（partial），283/283 条通过，0 失败，1730 s（s5 1552 s）。日志 `logs/check_hvx2_s8a.log`，`hv2-s8a/status.json`。
- 同样的命令 u8（`pkg/maxpool-u8-hvx`，`--run-dir ../../hv2-u8a`）：283/283，0 失败，1854 s。日志 `logs/check_hvx2_u8a.log`，`hv2-u8a/status.json`。
- `… --run-dir ../../hv2-s8b --stages s9`：rc=3，7/7 通过，0 失败，3961 s；u8（`hv2-u8b`）7/7，3939 s。日志 `logs/check_hvx2_{s8,u8}b.log`。
- 这些分段运行合起来覆盖 s0–s10 全部门禁，各包的包内容在四次运行之间没有改动（`pkg/` 在运行前最后一次生成，运行期间未动）。**不分段整跑（交监督者，约 1.6 h）：** `cd pkg/maxpool-s8-hvx && python3 proof/check.py --jobs 32 --run-dir ../../hv-s8-full`，u8 同理 `cd pkg/maxpool-u8-hvx && python3 proof/check.py --jobs 32 --run-dir ../../hv-u8-full`（运行目录必须为空、离仓库根不超过 5 层；预期 rc=0）。
- 通过的关键门禁（与第 11 轮同，现在含 s2）：s5 四个 QCP 单元 goal 与存档逐字节相同、proof 全 Qed、Print Assumptions 只有白名单公理、`addr_of_arrow_field_inv` 不出现、B1 扫描无重复地址；s6 合同相等 + 28 个变异体全部被拒；s7 调用闭包；s8 非空性见证；s9 库门禁（差分测试重跑）；s10 内核级差分（x86 原版对标量参考 1232 例 BAD 0，HVX 目标在 qemu-hexagon 7.2 v67、11.1.3 v68、v73 上逐用例哈希与 x86 相同）。

**包路径：** `/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w35-e2-maxpool/work/pkg/maxpool-s8-hvx`、`.../pkg/maxpool-u8-hvx`（各约 19 MB，含 `impl/`、`spec.c`、`spec/observation.v`、`proof/{bridge,lowered,check.py,…}`、`ledger.json`、`README.zh-CN.md`）。RVV 两个包没有动。没有新的 QCP 缺陷。

**下一步 / 注意：** 修改 `dev/mp` 的任何库文件都会使已编译的单元 `.vo` 失效；如果监督者要求改合同或库，需要整份重编（约 16 分钟）并重新组装。

---

（以下为第 11 轮的记录，其中「阻塞 T13」「包不能算完成」已被本轮取代。）

## 第 11 轮（2026-11-20 起）—— HVX 两个迁移（s8-HVX、u8-HVX）：包已组装，除一道等工具规则的门禁（T13）外全部通过

**结论：** `pkg/maxpool-s8-hvx/`、`pkg/maxpool-u8-hvx/` 已组装并分阶段运行：除 s9 外的 10 个阶段各 282 条门禁，281 条通过，唯一失败是 **s2「HVX 单元的 C token == 规则工具输出」**，原因是规则工具 v1.23.5（仓库 v1.23.7 也一样）对 `--isa hvx` 不触发 R66，被证明的单元用 `qcp_conv_u64_s64(kernel_elements)`，工具输出里仍是 `(ptrdiff_t) kernel_elements`，**两者只差这一处表达式**（`difflib` 对 token 序列的比对已核实）。这是工具缺口（`REQUEST-TOOL.md` T13，附规则草案与语义依据），不是证明问题；没有手改、没有自己写改写脚本，所以在工具提供规则、包用新工具重新生成之前，**这两个包不能算完成**。s9（库门禁，含差分测试重跑）两个包各自单独跑，7 条门禁全部通过（s8 5282 s，u8 5197 s）。没有发现 x86 与 HVX 的不等价，差分测试（3 个模拟器、2464 例）逐用例哈希全部相同。

**最终命令与结果（运行目录都在 `work/` 下，离仓库根 5 层）：**
- `cd pkg/maxpool-s8-hvx && python3 proof/check.py --jobs 32 --run-dir ../../hv-s8a --stages s0,s1,s2,s3,s4,s5,s6,s7,s8,s10`：rc=1（partial，`passed:false`），282 条门禁 281 通过、1 失败（s2，上述 T13），2167 s（s5 1888 s）；日志 `logs/check_hvx_s8a.log`，`hv-s8a/status.json`。
- `cd pkg/maxpool-u8-hvx && python3 proof/check.py --jobs 32 --run-dir ../../hv-u8a --stages s0,...,s10（同上）`：同样 281/282，唯一失败同上；日志 `logs/check_hvx_u8a.log`，`hv-u8a/status.json`。
- s9：`cd pkg/maxpool-{s8,u8}-hvx && python3 proof/check.py --jobs 32 --run-dir ../../hv-{s8,u8}b --stages s9`：rc=3（partial），7 条门禁全部通过、0 失败，s8 5282 s、u8 5197 s（两个同时跑，宿主负载 300–600；单个整跑超过后台 2 小时上限的风险见 REPORT 第 10 轮）；`hv-s8b/status.json`、`hv-u8b/status.json`，日志 `logs/check_hvx_{s8,u8}b.log`。一次完整的 rc=0 整跑要等 T13 解决后由监督者在没有 2 小时上限的环境里跑：`cd pkg/maxpool-s8-hvx && python3 proof/check.py --jobs 32 --run-dir ../../hv-s8-full`（u8 同理，运行目录离仓库根不超过 5 层）。
- B1 扫描：`check.py` 内置（`w18-qcp-byvalue-audit/work/tools/scan_goal.py` 的副本，`proof/lib/scan_goal.py`），对三套策略 goal 和四个单元 goal 全部通过（"0 VCs with duplicate-address LHS"）。
- 通过的关键门禁：s5 四个 QCP 单元（x86 wrappers、x86 kernel、HVX kernel、spec）QCP 重生成 goal 与存档逐字节相同，proof 全部 Qed，Print Assumptions 只有白名单公理，`addr_of_arrow_field_inv` 不出现；s6 合同相等（bridge.c = spec 单元 = 各 kernel 单元，含 28 个变异体全部被拒、空白正对照）；s7 调用闭包；s8 非空性见证；s10 内核级差分（x86 原版对标量参考 1232 例 BAD 0，HVX 目标在 qemu 7.2 v67、11.1.3 v68、v73 上与 x86 逐用例哈希相同，s8 与 u8 各一套）。

**包的内容（`scratch/build_pkg_hvx.py` 组装，`scratch/check_template_hvx.py` 生成 `proof/check.py`）：** `impl/x86`（原版逐字节）、`impl/hvx`（XNNPACK 模板 `src/f32-maxpool/maxpool.c.in` 的 HVX 实例，`tools/xngen` 生成一次、未手改，命令写在 ledger）、vendored 库 v1.7.2 与钉死的规则工具 v1.23.5（`2d1a2ef9…`）；单元 x86-wrappers、x86-kernel 与 RVV 包中的完全一样（合同 `mp_ctx(…,15)`），新增 hvx-kernel（合同 `mp_ctx(…,127)`：`xnn_load_tail_*` 读整个 128 字节窗口，XNNPACK 在 Hexagon 上 `XNN_EXTRA_BYTES = 128`）和 spec（`equivalent` 同时要求两个 `mp_ctx`，没有 vsetvl 模型）；HVX 一侧所有 `xnn_*` SIMD wrapper 用库 v1.7.1/1.7.2 的合同（`hvx/hvx_wrapper_contracts.h`，平凡转发的 max/min 与带尾掩码的 load_tail / load_tail_safe / store_tail，其忠实性是库门禁 g09 的差分证据）；`[VEKTO-M-local-aligned]`（用户 11-20 已签字）只用于 x86 一侧的 `padded[16]`，已写进 ledger、spec.c 注释和 README；HVX 目标里的 `XNN_FORCE_REALIZATION(vmin|vmax)`（空模板 asm，无副作用）在非预处理输出里是宏调用，单元前端把它定义为空，s2 有门禁核对 XNNPACK 的 common.h 中该宏确实是空模板 asm。

**新增条件（待监督者审核）：**
- `HVX-over-read`：HVX 一侧每个源行可读 `channels + 127` 字节（依据 XNNPACK 在 Hexagon 上 `XNN_EXTRA_BYTES = 128`，`include/xnnpack.h:27-32`）。
- `VEKTO-M-ilp32`（候选，需要监督者 / 用户裁定）：QCP 只有 64 位（LP64）模型，Hexagon 目标是 ILP32（`size_t`、指针 32 位）。证明针对 QCP 的 LP64 文本语义，证明域（所有尺寸 < 2^62）包含 Hexagon 上全部不回绕的调用；32 位回绕的行为不在证明范围内。对尺寸和地址都不超过 32 位的调用，ILP32 与 LP64 下这个整数内核的执行一致（差分证据：s10 把 HVX 目标当真正的 ILP32 二进制运行）。前几个 HVX 包（w33、w37）的 ledger 没有写这一条，建议统一补。

**发现的问题与下一步：**
1. **T13（阻塞）：** R66 对 `--isa hvx` 不触发，见 `REQUEST-TOOL.md`。工具出规则后：把钉住的工具换成新版本，重新运行 `scratch/build_pkg_hvx.py {s8|u8}`（lowered 重新生成，单元文本不变，因为单元里已经是规则会产生的 `qcp_conv_u64_s64(kernel_elements)`），再整跑 `check.py`，预期 s2 通过。开发期的替换在 `dev/hvx/gen_hvx_kernel.py` 的 `DEV ONLY` 段，正式门禁里没有任何替换。
2. HVX 目标的 over-read 比 x86 大得多（127 对 15 字节）。若监督者认为 `channels + 127` 不应写成输入域条件，则 HVX 迁移的 `equivalent` 在 `XNN_EXTRA_BYTES = 16` 的调用者（非 Hexagon 构建）下不成立——这不是缺陷，XNNPACK 在 Hexagon 构建里本来就要求 128。
3. 开发期教训：dev 模式（`all: try (idtac "FAILED"; admit)`）报 0 失败不等于通过——一个 bullet 结构曾在 Qed 版本里留下开放目标（entail_wit_1，HVX 的 splat 相等 `hvx_vsplatb (signed_last_nbits lo 8) = hvx_vsplatb lo` 要单独的引理 `hv_splat_sl8/ul8`）；任何 `dev/mp` 库的改动都会使已编译的 auto `.vo` 失效（"makes inconsistent assumptions"），要整份重编（约 16 分钟）。
4. 产物位置：`dev/hvx/`（生成器、策略、etac、端口脚本）、`dev/mp/MpHvx{Ctx,K,Lane,End}.v`、`scratch/{hbatch,hptr,hvx_dev,assemble_hvx,run_eq_hvx,build_pkg_hvx,check_template_hvx,gen_hvx_end,hvx_end_proofs}.py`、`dev/eq/gen_spec_hvx.py`、`difftest/maxpool_dt_hvx.c`（SLACK 128）。

## 第 10 轮（2026-11-20）—— s8-RVV、u8-RVV 两个包已组装；门禁整跑的结果见本节「最终结果」

**结论（本节写作时）：** 两个包 `pkg/maxpool-s8-rvv/`、`pkg/maxpool-u8-rvv/` 已组装完成。第一次整跑（空目录、`--jobs 32`）里 s0–s8、s10 全部通过（每包 340+ 条门禁，0 条失败），只有 s9 因为包里的库目录是只读的而失败（库门禁在原地编译、写 `.glob`）；已修正（check.py 先拷出可写副本），整跑重做中。**HVX 两个迁移尚未开始。** **待监督者审核、待用户签字：** 条件 `VEKTO-M-local-aligned`（局部数组 `aligned(16)` 的一条显式 `qcp_assume_aligned`）；`X86-over-read`（`channels + 15` 字节余量，XNNPACK 的 XNN_EXTRA_BYTES）；像素循环 Inv 的幽灵析取写法（见下）。

**最终结果（11-20）：** `maxpool-u8-rvv`：`python3 proof/check.py --jobs 32 --run-dir ../../fin-u8`，**rc=0，`passed: true`，359 条门禁 0 失败，6928 s**（s5 单元 2145 s，s9 库门禁 4550 s；`work/fin-u8/status.json`，日志 `logs/check_u8_fin.log`）。`maxpool-s8-rvv`：`python3 proof/check.py --jobs 32 --run-dir ../../fin2-s8`，**rc=0，`passed: true`，359 条门禁 0 失败，6379 s**（`work/fin2-s8/status.json`，日志 `logs/check_s8_fin2.log`；第一次 `fin-s8` 的后台任务在 s9 阶段被后台时限杀掉，已删除）。两个包都是 s0–s10 全阶段的完整运行（非 partial）。注意：库的 HVX 差分测试从自己所在目录向上最多找 12 层来定位 qemu/zig 工具，所以 `--run-dir` 必须离仓库根不超过 5 层（check.py 的 s9 有显式门禁和说明）；运行目录放在 `work/` 下即可。
**注：`work/fin-u8`、`work/fin2-s8` 两个运行目录已不在磁盘上（误删，只剩日志 `logs/check_u8_fin.log`、`logs/check_s8_fin2.log`），所以上一段的 rc=0 只有日志为证，`status.json` 已丢；以下面的分阶段复检和监督者的整跑为准。**

**重建后的复检（11-20，用户签字 `[VEKTO-M-local-aligned]` 之后重建的包，spec.c 不变，ledger/README 记录签字）：** 重建后的整跑（`fin3-*`、`fin4-s8`）在 s9 库门禁阶段被后台 2 小时上限杀掉（宿主负载 400–900，s9 单独就要 1.5–2 h），0 条门禁失败。因此改为分阶段复检（`--stages`，退出码 3 = partial，**不是**完整通过）：对每个包，`--stages s0,s1,s2,s3,s4,s5,s6,s7,s8,s10` 一次，`--stages s9` 一次，四次运行全部 0 失败：`maxpool-s8-rvv`：`work/fin5-s8a`（352 条门禁，0 失败，日志 `logs/check_s8_fin5a.log`）、`work/fin5-s8b`（s9，7 条，0 失败，`logs/check_s8_fin5b.log`）；`maxpool-u8-rvv`：`work/fin5-u8a`（352 条，0 失败，`logs/check_u8_fin5a.log`）、`work/fin5-u8b`（s9，7 条，0 失败，`logs/check_u8_fin5b.log`）。各目录的 `status.json` 记录完整命令行。重建只改了 ledger 的条件字段与 README，所以上面一行的 rc=0 整跑（`fin-u8`、`fin2-s8`，签字之前的包）加这四次分阶段运行覆盖 s0–s10 全部门禁；**要一个重建后包的单次 rc=0 记录，需要监督者在没有 2 小时上限的环境里跑：** `cd pkg/maxpool-s8-rvv && python3 proof/check.py --jobs 32 --run-dir ../../fin6-s8`，u8 同理（`--run-dir` 必须离仓库根不超过 5 层，宿主空闲时约 1.8 h）。已清理 `fin3-*`、`fin4-s8`（只读残留，已 chmod 后删除）。HVX 两个迁移（s8-HVX、u8-HVX）未开始。


**最终命令（每个包，从空目录）：** `cd pkg/maxpool-<v>-rvv && python3 proof/check.py --jobs 32 --run-dir <空目录>`；`<空目录>/status.json` 记录完整命令行与每道门禁。运行目录：`scratch/final2-s8/`、`scratch/final2-u8/`；日志 `logs/check_{s8,u8}_final2.log`。

**包内容与门禁（`scratch/build_pkg.py` 组装、`scratch/check_template.py` 生成 `proof/check.py`）：** 钉死的规则工具 v1.23.5（`2d1a2ef9…`，取自监督者备份 `rechecks/tool-v1236/repo-v1235-backup/`，仓库工作树已是 1.23.6）、完整 vendored 库 v1.7.2（`SHA256SUMS` 逐文件核对）、x86 原版（与 XNNPACK 检出逐字节相同）、新写的 RVV 目标（`targets/*.c`，冻结哈希，u8 由 `derive_u8.sh` 从 s8 导出）。阶段：s0 身份；s1 规则工具重跑；s2 注释外 token 与 lowered 输出一致（只允许每条 R64 记录一条 `qcp_assume_aligned`）；s3 库+模型库编译；s4 策略（StrategyCheck、证明）；s5 八个 QCP 单元（x86 wrapper、x86 kernel、RVV×3、`equivalent`×3）：QCP 重生成并与存档 goal 逐字节比对、B1 扫描、编译、`Module VC_Correctness : VC_Correct`、每条必需引理的 `Print Assumptions` 对白名单、禁用文本；s6 合同相等（单元 = bridge.c = spec 单元，wrapper 的单元定义 = kernel 单元声明）加 28 个单点变异的自测；s7 调用闭包（每个被调函数要么在本包里有证明函数体，要么是库合同）；s8 非空性见证（语句由 spec.c 机械生成，对 VLEN 128/256/512 各证一次，`Closed under the global context`）；s9 库门禁（vendored 库的 `run-gates.sh`：x86/common/common170/common171/rvvhvx，差分测试重跑、Coq 数据重生成）；s10 内核级差分（原版 x86 在本机，RVV 目标在 qemu VLEN 128/256/512，1232 例，与标量参考一致，逐例哈希与 x86 相同）。

**本轮的实质发现与改动：**
- **像素循环 Inv 必须允许最后一个像素之后指针回绕：** `input_increment == 8*step` 允许 step 接近 2^61，`input_pre + (P-1)*step*8 < 2^62` 只约束到 P-1 个像素，所以 `input == input@pre + step*p` 在最后一个像素之后对合法输入可以为假（合法输入上 `unsigned_last_nbits` 回绕）。x86 kernel 的 Inv 改成 `exists pi pio po. input == pi && … && (output_pixels == 0 || (pi == … && …))`（幽灵变量是必须的：裸的 `output_pixels == 0 || input == …` 会让 QCP 把 `||` 提到整个断言外层，局部变量的 cell 漏到左端）。不改函数合同、不缩输入域；新条件 `VEKTO-C-sizes` 记录了 2^62 的上界。
- **合同不一致被抓出：** 旧的 s8w/u8w 最终证明是在更早生成的 `gen/` 上做的（`xnn_storeu_*` 合同是 `16 <= m`），而 kernel 单元里声明的是 `m == 16`；用当前生成器重生成并重证（s8w 179 条、u8w 181 条）。s6 的"wrapper 单元定义 = kernel 单元声明"门禁现在会拦住这类问题。
- **RVV u8 单元合同里 params 的 store 类型** 原来是 `int`，XNNPACK 的 `xnn_u8_minmax_params` 字段是 `uint32_t`（x86 u8 单元就是 `unsigned int`）；`dev/gen_rvv_unit.py` 已改为 `unsigned int`，RVV 六个单元已按真的 T5 合同（`qcp_conv_u64_s64` 取自库 `common_contracts_v171.h`）、v1.23.5 工具输出、v1.7.2 头重新生成并重证。
- **库 v1.7.2 重新定基；规则工具钉 v1.23.5（不是仓库当前的 1.23.6）。**
- **观察关系：** `outputs_related P C oinc A B := Zlength A = Zlength B /\ forall i, mp_written … i -> Znth i A 0 = Znth i B 0`（只比较被写字节；跨距空隙不观察）；`dev/mp/MpObs.v` 证明模型输出在被写位置上与输出数组初始内容无关，所以两个输出缓冲区的初始内容可以任意且互不相同。
- **条件登记（ledger.json `conditions`）：** `VEKTO-C-018`（不重叠）、`X86-over-read`（C，来源 XNNPACK 运行时保证 XNN_OOB_READS/XNN_EXTRA_BYTES，排除原版越界读）、`VEKTO-M-local-aligned`（M，**待用户签字**）、`VEKTO-C-sizes`、`VEKTO-C-outputs`。没有声称原版不等价；没有需要在 C/QEMU 级复现的反例。
- 工具与流程文件：`dev/x86/{gen_x86_kernel,gen_x86_unit,gen_proofs,x86_tac}.py`、`dev/x86/etac/*.tac`、`dev/x86/port/`、`dev/mp/{MpX86End,MpX86EndU,MpObs}.v`、`dev/eq/{gen_eq,gen_spec,gen_proofs_eq}.py`、`scratch/{assemble_x86,assemble_unit,final_check,final_check_rvv,build_libs,run_eq,build_pkg,check_template,witness_gen}.py`。

**发现的问题 / 下一步：**
1. 等整跑结果；失败的话修了再整跑（每个包整跑约 1–1.5 小时，其中 s9 约 40 分钟）。
2. HVX：`targets/*-hvx-u128.c` 已有，库 v1.7.1 已含 18 个 HVX wrapper 合同；单元生成、策略、证明、`equivalent`（x86 对 HVX，注意 HVX 的 over-read 与向量长度 `__HVX_ARCH__`、128B）都未做。
3. 包里 `proof/check.py` 的 s10 依赖本机 AVX/SSE 与 `sol-pipeline-comparison` 目录下的 zig/qemu；s9 依赖仓库根（`.local/qcp`、`benchmark/XNNPACK`）。
4. 已知限制：部分正确性、无终止性；RVV 目标是新代码（`equivalent` 证明的正是它与 x86 原版一致）；QCP 的 C 语义参数/公理在可信基里（白名单）。

## 第 9 轮（2026-11-17，库 v1.7.1 已发布）—— 已完成，细节保留


- **工具 v1.23.5（监督者 11-17，R66 `--u64-conv-provider`）：** `rvv_ptr_lower.py` sha256 `2d1a2ef91e6f29c96d3ff274312cd124c661b19ed92d6824c5ba7c653b815e38`（钉死）。x86 预处理单元的命令行现在是 `--isa x86 --preprocessed --alpha-rename-shadowed --brace-case-body --drop-vector-self-assign --drop-always-inline --drop-fallthrough-attr --local-aligned-sidefile --u64-conv-provider`（`scratch/x86pre.py --tool` 已加；`check.py`/ledger 写同一串）。工具输出里 `for (ptrdiff_t k = qcp_conv_u64_s64(kernel_elements) - 9; …)` 已由工具生成，`gen_x86_kernel.py` 里的 DEV-ONLY 替换已删除（改成断言工具输出里恰有一处）；生成出来的 `s8k/kernel.c` 与之前逐字节相同，所以已有的证明结果不变。**RVV 一侧：** 六个 RVV 单元还在用旧的 `tool-run/v122` 输出加 `--cast-contract` 模拟替换；打包 RVV 时要用 v1.23.5 重新跑工具（加 `--u64-conv-provider`，其余 RVV 标志不变）并去掉 `--cast-contract`，库合同换成真的 `common_contracts_v171.h`（`conv_u64_s64`），这些 RVV 单元的 `Print Assumptions`/VC 要重跑一遍——还没做。
- **库 v1.7.2 重新定基（11-19）：** `dev/x86/lib/X86Lib.v` 换成 v1.7.2 的版本（v1.7.2 只在 v1.7.1 上加内容；`X86Lib.v`、`x86_contracts.h`、`rvv_contracts_vlen*.h` 的文本变了，其余同），x86 四个单元与 RVV 六个单元都用 v1.7.2 头重新生成。x86 两个 kernel 单元的 `kernel_goal.v` 与旧的逐字节相同（证明陈述不变）；**发现并修正：** 旧的 s8w/u8w 最终证明是在更早的 `gen/` 上做的，其中 `xnn_storeu_*` 合同是 `16 <= m`，而 kernel 单元里声明的是 `m == 16`——合同不一致，门禁会拒绝。现已用当前生成器重生成 wrapper 单元并重证（s8w 179 条、u8w 181 条）。库、Mp 模型库已按新 `X86Lib.vo` 全部重编（`scratch/build_libs.py`，依赖序分层并行）。
- **RVV 六个单元（真的 T5 合同）：** 用 v1.23.5 工具输出重新生成，库 v1.7.2 头；`qcp_conv_u64_s64` 现在是 `common_contracts_v171.h` 的合同（`__return == conv_u64_s64(x@pre)`），原先的模拟析取合同和 `_1/_2` 分支消失，所以 `entail_wit_22`、`safety_wit_23/44` 换成 `scratch/t22n.tac`、`ts23n.tac`、`ts44.tac`（用 `conv_u64_s64_lt` 和 `nx_bound`）；`assemble_unit.py` 的 import 加了 `CommonLibV171`。六个单元 auto（Qed，约 1000 s）全部通过，manual 重跑中。RVV u8 合同里 params 的 store 类型改为 `unsigned int`（见下）。
- **十个单元全部 Qed（11-19 夜，开发树，库 v1.7.2、工具 v1.23.5）：** x86 s8w/u8w/s8k/u8k，RVV s8/u8 × VLEN 128/256/512（每个 207 条必需引理，auto 约 1000 s、manual 84–330 s，`final_check_rvv.py`：Module VC_Correct 通过，Print Assumptions 公理并集全在白名单内，无 `addr_of_arrow_field_inv`），`equivalent` 单元 s8/u8 × 3（4 条 VC，final 模式 Qed）。B1 扫描（`w18-qcp-byvalue-audit/work/tools/scan_goal.py`）对 x86 四个、RVV 与 eq 的代表 goal：0 个重复地址 LHS。
- **包的搭建（11-19，进行中）：** `scratch/build_pkg.py <s8|u8>` 从已验证的开发产物组装 `pkg/maxpool-<v>-rvv/`（impl、shim、完整 vendored 库 v1.7.2、规则工具+配置钉死、`spec.c`+`proof/bridge/bridge.c`（由 `dev/eq/gen_spec.py` 生成，两个 kernel 合同逐字取自单元）、`spec/observation.v`、lowered 输出、units、goals/proofs、Mp 模型库、strategies、见证、`ledger.json`）；`proof/check.py` 由 `scratch/check_template.py` 生成，门禁阶段 s0 身份、s1 工具重跑、s2 单元 token 比对、s3 库编译、s4 策略、s5 单元（QCP 重生成并逐字节比对 goal、B1 扫描、编译、Module 检查、Print Assumptions）、s6 合同相等+变异自测、s7 调用闭包、s8 非空性见证（语句由 spec.c 机械生成，`scratch/witness_gen.py`；`scratch/NonEmpty.v` 已对 s8/u8 编译通过，`Closed under the global context`）、s9 库门禁（vendored 库的 `run-gates.sh`，差分测试重跑）、s10 内核级差分（原版 x86 在本机，RVV 目标在 qemu VLEN 128/256/512，`difftest/maxpool_dt.c`，各 1232 例，s8/u8 都与标量参考一致、与 x86 输出逐例相同）。
- **x86 侧四个单元的 Qed 结果汇总（11-19，均由 `scratch/assemble_x86.py <unit> <logic> --run` 生成于各自 `final/`）：** s8w（179 条必需引理，auto 124 s + manual 51 s）、u8w（181 条，131 s + 56 s）、s8k（459 条）、u8k（461 条），全部 `rc=0`，`Module VC_Correctness : VC_Correct` 通过，`Print Assumptions` 的公理并集都在 `assumptions-allowlist.STANDARD.txt` 里（`CNotation.*` 参数/公理、`Snaive_C_Rules64.eval_addr`、`functional_extensionality_dep`、`propositional_extensionality`），没有 `addr_of_arrow_field_inv`。这是开发树里的结果，不是 check.py 门禁运行。
- **u8 x86 kernel 单元也已 Qed（11-19，`dev/x86/u/u8k/final/`）：** `assemble_x86.py` 全部 rc=0（goal 20 s、auto 873 s、manual 229 s、check 3 s、assumptions 86 s，461 条必需引理），公理并集的核对（`final_check.py`）进行中。u8 的 etac 由 s8 的 `dev/x86/etac/s8_*.tac` 经 `x86_tac.tr_u` 文本映射得到；新增 `dev/mp/MpX86EndU.v`（u8 的 chunk/lane 引理）。
- **`equivalent` 单元（dev，11-19）：** `dev/eq/gen_eq.py <s8|u8> <vlen> dir` 生成：两个 kernel 的合同**逐字节**取自各自单元的 `kernel.c`（x86 `dev/x86/u/<v>k`、RVV `dev/u/<v>-<vlen>`），再加 `equivalent`（Require：`vsl_ok`、两个输出缓冲区等长且各带自己的 `mp_ctx`（x86 w=15，RVV w=0）、指针表/源缓冲区共享；Ensure：`exists LA LB, __return == 1 && outputs_related(P, C, oinc, LA, LB) && …`）。观察关系在 `dev/eq/spec/Observation.v`：`outputs_related P C oinc A B := Zlength A = Zlength B /\ forall i, mp_written … i -> Znth i A = Znth i B`（只比较每个像素每个通道写出的字节，跨距空隙不观察）；`dev/mp/MpObs.v` 证明 `mp_runz_obs`：模型输出在写出位置上与输出数组的初始内容无关。6 个单元（s8/u8 × 128/256/512）QCP 符号执行都通过，每个只有 4 条 VC（safety、两条 callee 前置 partial_solve、return）；`scratch/run_eq.py` 开发模式证明 6 个全部 0 个 FAILED（`rc 0`）。**发现并修正：** RVV u8 单元合同里 `store(&(params->scalar.min), int, lo)` 的类型应是 `unsigned int`（XNNPACK 的 `xnn_u8_minmax_params` 字段是 `uint32_t`，x86 u8 单元就是 `unsigned int`）；`gen_rvv_unit.py` 已改，RVV 六个单元已按新工具输出（v1.23.5，真的 `qcp_conv_u64_s64` 合同，库 v1.7.2 头）重新生成，Qed 组装正在跑（`logs/assemble_rvv_v1235.log`）。
- **s8 x86 kernel 单元已完成（11-19，Qed 模式，`dev/x86/u/s8k/final/`）：** `scratch/assemble_x86.py dev/x86/u/s8k MpX86s8k --run` 从 QCP 骨架生成 `final/{kernel_goal,kernel_proof_auto,kernel_proof_manual,kernel_goal_check}.v`（自动类 285 条 + 手工类 174 条 + 指针表 50 条，无 Admitted），编译 rc=0：goal 23 s、auto 842 s、manual 155 s、`Module VC_Correctness : VC_Correct` 通过（459 条必需引理全部提供）。`Print Assumptions`（`scratch/final_check.py` + `scratch/axiom_union2.py`，完整日志 `final/check_assumptions.full.log`）459 条引理的公理并集：`CNotation.{sizeof_struct/union/enum/alias_type, eval_addr_expr, eval_addr_expr_congr, LE_arrow_field_congr, RE_addr_of_congr, rvalue_expr_equiv}`、`SeparationLogic.Snaive_C_Rules64.eval_addr`、`FunctionalExtensionality.functional_extensionality_dep`、`PropExtensionality.propositional_extensionality`，全部在 `assumptions-allowlist.STANDARD.txt` 里；**没有** `addr_of_arrow_field_inv`。u8 kernel：auto 286 条（dev）与 manual 175 条（dev，严格检查）都已通过，Qed 模式组装正在跑（`logs/assemble_u8k.log`）。**待做：** 由 x86 kernel 与 wrapper 包（s8w/u8w）合成 x86 侧的最终定理、RVV 侧用 v1.23.5 重生成、bridge/spec.c/ledger/check.py、HVX。
- **续跑（11-19，宿主重启后；s8 kernel 的 entail 全部有证明）：** (1) 自动类 283 条 VC（safety/partial_solve/return 以外的 auto 部分）整批编译 `rc 0 failed 0`（`logs/kb_all_auto.log`，764 s）；(2) 手工类（entail）全部逐条做出：首趟 24 条槽位 VC（`dev/x86/port/gen_manual_ptr.py`，14 s）、后续趟 26 条（`gen_manual_ptr1.py`，Qed 模式 26 个文件全过）、其余 18 条（1、19–24、43–50、return_1）各有 `dev/x86/etac/s8_<vc>.tac`；新引理文件 `dev/mp/MpX86End.v`（`lane0'`、`chunk_end0x`（n≤16，用于 21 和 23_1）、`lane1'`、`chunk_end1x`（n=16）、`chunk_end1y`（n≤16，R 由 `mp_tail_rel` 给出，用于 47_1））。(3) **像素循环 Inv 改动（有依据）：** 原先 Inv 无条件断言 `input == input@pre + step*p` 等指针等式；最后一个像素之后这些指针会按 2^64 回绕（`input_increment == 8*step` 允许 step 接近 2^61，`input_pre + (P-1)*step*8 < 2^62` 只约束到 P-1 个像素），等式在合法输入上可以为假，所以 VC 50 在最后一个像素不可证。改成 `exists pi pio po. input == pi && … && (output_pixels == 0 || (pi == … && pio == … && po == …))`（不改函数合同，不缩输入域，只是 Inv 在循环出口处不再承诺指针值）。直接写 `output_pixels == 0 || input == …` 会让 QCP 把 `||` 提到整个断言外层，局部变量的 cell 漏到左端，所以要用幽灵变量。QCP 用路径条件 `output_pixels <> 0` 自动消去左支，VC 49 只需把 `subst input` 改成 `subst pi`。(4) dev 模式的检查改成每条引理 `all: try (idtac "FAILED"; admit)`（原先只对最后一个 tactic 的产物有效）。(5) 整批手工 VC 重跑（`logs/kb_all_manual.log`）进行中。
- **续跑（11-17，shell 恢复后）：** s8 kernel 的全部 partial_solve VC（27–35、48、60–93，共 44 条）现在在 auto 模式下编译通过（`logs/kb_ps27.log`、`logs/kb_ps60.log`，`rc 0 failed 0`；wit_48 单跑 `rc 0`）。两处修复：(1) `gen_x86_kernel.py` 的尾块 carve/join Assert 补上 `c <= channels@pre`（原先缺这个事实，导致 `0 <= addr + (channels - c) - fb` 不可证；kernel 单元已重新生成并重跑 QCP 符号执行 rc=0，84 s）；(2) `MpX86Chunk.v` 加 `reg_ok_{max,min}_epu8`，`MpX86K.v` 加 `kx_regok` 并进 `kx_tac`（`mp_reg_ok` 由 min/max/loadu/set1 的无条件引理合成）。全部 VC 的整批 auto 编译（`scratch/kbatch.py … '.' auto`）后台版本因 shell 卡顿没有真的启动，没有结果。
- **环境阻塞（11-17 本轮末，已部分缓解）：** 工具 v1.23.5 接入完成后，Bash 工具在本机上连 `echo ok` 都在 60 s 内跑不完（`loadavg` 之前读到 672 到 1 万以上），因此 s8 kernel 的 partial_solve VC 批次（27–35、48、60–93）没有重跑，本轮没有新增 VC 结果。我启动的几个无输出探测命令已 TaskStop，没有遗留的 coqc/qcp（未能用 pgrep 复核，因为 shell 无响应）。下一步（宿主恢复后）：`python3 -I scratch/kbatch.py dev/x86/u/s8k MpX86s8k 'u16_partial_solve_wit_(2[7-9]|3[0-5]|48)$' auto 560`，一次只跑一批。

**最新状态（本轮末尾，写在 shell 卡死之后）：** 监督者 11-17 的裁定：T12 交工具维护者做成 R66 `--u64-conv-provider`（工具 v1.23.5），发布前 DEV-ONLY 替换只留在开发里；对齐前提的做法（每条 alignments.json 记录插入一条 `qcp_assume_aligned(&padded[0], 16);`，`check.py` 检查被证 token = 工具输出 + 每条记录一条调用）临时批准，登记为 `[VEKTO-M-local-aligned]`，交用户签字；合同声明暂留在单元前端。
- **s8 kernel 的 per-VC-kind 战术（开发模式，`dev/x86/x86_tac.py:kernel_tac` + `dev/mp/MpX86K.v`，`dev/mp/MpX86Ctx.v`：`ctx_weak0`、`rows15`）：** safety 全部通过（140 个，含 wrapper 的，71 s）；`partial_solve_wit_1..29` 里除 23、25–29 外全过（29 个，173 s）；`wit_30..59` 里除 30–35、45、47、48 外全过（30 个，196 s）；失败的都是 chunk 循环的 carve/存储/Inv 相关（要 chunk 引理，见下）；`wit_60..93`（第 2 遍之后，`exists g` 的大上下文）单批 34 个 570 s 超时，没有结果（每个 ~20 s 以上）。manual 的 109 个 kernel VC（槽读取 entail、Inv、return）还没有开始：`dev/x86/port/` 里是 RVV 的 `gen_manual_ptr*.py`、`gen_manual_misc.py`、`varutil.py` 的副本（`varutil` 已改成认 `s8k/u8k` 目录和 x86 的函数名前缀；`gen_manual_ptr.py` 对 s8k 能生成 24 个第一遍槽 VC 的证明，**未编译**；第 2 遍的编号比 RVV 大 2：`entail_wit_25+2j`）。
- **新文件：** `dev/mp/MpX86Chunk.v`（`scratch/gen_chunk.py` + `gen_chunk2.py` 生成）：`reg_ok_{max,min}_epi8/loadu/set1`（`xnn_store_tail` 合同要 `mp_reg_ok`）、`s8_loadu`、`s8_set1`、`lane_tree`（已编译）；`lane_slots`/`lane0`/`lane1`（s8：max/min 树逐字节 = `mp_tree`/`mp_accz`，第 0 遍与第 t 遍各一个）**已编译通过**（`dev/mp/MpX86Chunk.v`，6 s）。更正：之前写的"编译卡死、是我的死循环"不对——那几分钟 shell 连 `echo` 都执行不了，是**宿主机整体过载**（`/proc/loadavg` 读到 4653/4765/3107，我这边没有任何残留进程），不是引理的问题；机器偶尔会这样，遇到时先看 `cat /proc/loadavg`，等恢复再跑。
- **更新（本轮结束前）：** `kx_tac` 加了 `UIntArray::full_to_undef_full`（局部向量 `vacc` 被 `qcp_copy` 覆盖前）和 `x86_sub`（把 `o = output@pre + pos*1` 代进窗口地址）。s8 kernel `partial_solve_wit_1..59` 现在只剩 **27–35 和 48 不过**（尾块：`xnn_store_tail` 的合同要 `mp_reg_ok(V)`，要用 `MpX86Chunk.v` 的 `reg_ok_*`；以及 tail 的 `mp_tail_bytes` 前缀），`wit_60..93`（第 2 遍之后）还没有结果。`MpX86Chunk.v`（s8）：`lane0/lane1` 已通过，下一步是 `chunk_end_gen`（`x86_store_bytes_s` 的前 n 字节 = `mp_gen n (mp_accz …)`，再套 `chunk_end1` 的 uncarve 证明）和把 `lane*` 接到 Inv/carve 的 entail VC 上。
- **环境：** 本轮后半宿主机严重过载（`/proc/loadavg` 数百到四千，`sleep 200` 要 300 s 以上，`echo` 偶尔超时），所以很多批处理拿不到结果；`kbatch.py` 和后台任务一次只跑一个（同一个 `kernel_proof_auto_dev.v`）。
- 大批量编译注意：同一个单元的 `kernel_proof_auto_dev.v` 只有一个，**不要同时跑两个 `kbatch.py`**（互相覆盖，之前的"静默失败"就是这个原因）；`scratch/kbatch.py <unit> <lp> <vc regex> [auto|manual] [timeout]` 是现在的批处理入口。

- **x86 kernel 单元（`dev/x86/gen_x86_kernel.py <s8|u8> <dir>`）：s8 与 u8 整核 QCP 符号执行都通过**（s8 65 s、u8 55 s；`scratch/k1`、`scratch/k2`）。每个变体 834 个 VC，其中 kernel 本体 499 个（safety 75、entail 167、partial_solve 255、return 2；wrapper 部分约 335 个，已在开发模式证完）。生成器给工具输出加的只有注释：合同、pixel 循环 Inv、遍循环 Inv（`exists g`）、9 个指针槽的 expose/merge Assert（照搬 RVV 的槽逻辑）、16 字节 chunk 循环的 Inv 与窗口 carve、tail 块的 carve 与 join、所有 `xnn_loadu/load_tail/load_tail_safe` 调用点的 `where` 提示。合同里行窗口的余量 `w = 15`（`mp_ctx(..., 15)`，C-032 的 over-read：`xnn_load_tail_*` 读满 16 字节）。
- 生成中学到的（QCP 行为）：(1) 循环体内、局部向量还活着的位置不能放 Assert（段错误），所以 chunk 循环体末尾不放 merge Assert，由 Inv 的 VC 去合并输出窗口；(2) 有 `else` 缺失的 `if` 的 join Assert 要找对缩进的闭括号，tail 块里还有嵌套 `{}`；(3) wrapper 合同里用 `EX m` 的 `undef_full(p, m)` 调用点匹配不上 `full(p, n, ..)`：storeu 合同改成 `m == 16`、store_tail 改成 `num_elements == m`，并新增策略 12/13（`full(?p,?n1,?l)` 对 `undef_full(?q,?n2)`，`infer(q==p)`、`infer(n1==n2)`，可靠性已证）；(4) 第 1 遍之后窗口的地址写成 `pointer_offset(output@pre, pos, char)`（与合同前提同形）；(5) `do..while` 的 Inv 要放在 `}` 和 `while` 之间。
- **T12（新请求，`REQUEST-TOOL.md`）：规则工具 v1.23.4 没有 `(ptrdiff_t) kernel_elements → qcp_conv_u64_s64(kernel_elements)` 的改写。** 库 v1.7.1 的头注释说工具 v1.23 会做，但 `rvv_ptr_lower.py` 里没有（grep 为空）；QCP 对该转换报 `Constant size is too large`，整核跑不通。开发期 `gen_x86_kernel.py` 用字符串替换（DEV ONLY，正式门禁不能保留；RVV 的六个单元一直是这样做的）。工具规则出来之前，没有任何 kernel 包能进正式门禁。
- **kernel 单元已放进开发树：** `dev/x86/u/s8k`、`dev/x86/u/u8k`（`gen_x86_kernel.py` 生成，QCP 重新跑过，`gen/` 里有 283 个 auto 桩和 492 个 manual 桩，含 wrapper 部分；`kernel_goal.v` 编译 37 s，需要 `dev/x86/common/CommonLibV171.v`）。**证明还没开始：** 试了通用战术 `x86_gen` 跑 `partial_solve_wit_1..9`（30 个 auto 桩）：443 s，且 wit_5–9 失败——通用战术对 kernel 的 VC 太慢又不够用（每个失败要穿过全部 `first` 分支，含 16 路 `x86_bits`），要像 RVV 那样按 VC 种类写专用战术（`gen_auto.py` 的 TAC 很精简）。更正：之前以为长时间的后台 coqc 会无声消失，其实不是——`s8k` 的整份 auto 开发文件（283 个桩）后台编译在 3000 s 的超时处被终止（任务通知 exit 124；`cqd.py` 只在结束时才打印，所以日志一直是空的，`ps` 里也要用 `coqc` 之外的进程名才找得到）。结论不变：通用战术太慢，要换成按 VC 种类的专用战术。
- 下一步：证 kernel 的 499 个 VC。plan：(a) partial_solve/safety 里与槽读取无关的（loads、max/min、set1、copy）大多可用 `x86_gen` 的通用战术；(b) 9 个槽读取的 expose/merge、Inv 的 VC 照 RVV 的 `gen_manual_ptr*.py`、`MpPtr/MpLemmas2` 改写；(c) 新写 `MpX86Chunk.v`：`x86_store_bytes_s` 的 max/min 树 = `mp_gen 16 (fun k => mp_accz ...)`（用 `MpX86Byte.v` 的 `bsel_*`），以及 `store_tail` 的前 c 字节；`mp_reg_ok` 对 loadu/max/min/set1 结果的引理（`xnn_store_tail` 合同要求）。

- **T11 已由工具 v1.23.4 解决（监督者 11-17）：** `rvv_ptr_lower.py` sha256 `82fc84498b71fca448e6028459f32622a04ea132704244532c7a12d6f692c3b1`（钉死）。x86 预处理单元的完整命令行：`--isa x86 --preprocessed --alpha-rename-shadowed --brace-case-body --drop-vector-self-assign --drop-always-inline --drop-fallthrough-attr --local-aligned-sidefile`（`scratch/x86pre.py --tool`；`check.py` 与 ledger 都写这一串；R65 `--unsigned-intptr-arith` 本包用不到，不加）。输出里没有 QCP 解析不了的属性了，`gen_x86_unit.py` 里的 DEV ONLY 字符串替换已删除。
- **对齐前提：** R64 把 `xnn_load_tail_safe_{s8,u8}` 里 `padded` 的 `aligned(16)` 记在 `x86pre/{s8,u8}/out/pre.alignments.json`。单元生成器读这个文件，在对应声明后**机械地插入一条调用** `qcp_assume_aligned(&padded[0], 16);`，合同是（单元前端声明）`void qcp_assume_aligned(void *p, unsigned long long n) /*@ Require emp  Ensure p@pre % n@pre == 0 && emp */;`——即把"编译器兑现 aligned 属性"写成显式、可审计的前提（先例 w06 的 HVX `vtail`，监督者 11-09 接受）。`check.py` 要做的机械检查：被证程序的 token = 工具输出的 token + 恰好 alignments.json 里每条记录各一条这样的调用。**请监督者确认这条做法**，或者改成由库提供这个合同（建议放 `common`，v1.7.2）；我没有别的办法在 QCP 里表达局部变量的对齐前提（没有 `Assume` 注解）。ledger 条件 id：`X86-padded-align`。
- 用新工具输出（v1.23.4，带 R62/R63/R64，无任何开发期字符串替换）重新生成两个 wrapper 单元：QCP 符号执行都通过；开发模式证明重跑：s8w auto 115 + manual 63、u8w auto 116 + manual 64，**0 个 FAILED**（`scratch/{s8w,u8w}_t11.log`）。最终（Qed）模式的整单元编译对 u8w 还没做；kernel 单元、桥、`equivalent`、`check.py` 仍待做。

- 监督者 11-17：库 v1.7.1（`build/e2e3-workers-20261106/intrinsics-v1.7.1/`，T9 的 18 个 HVX wrapper 合同在 `hvx/hvx_wrapper_contracts.h`，T5 的 `qcp_conv_u64_s64` 在 `common/common_contracts_v171.h`）。x86/RVV/NEON 文件与 v1.7.0 逐字节相同，所以 x86 单元不需要换库；RVV 单元和 HVX 单元换库时再改（去掉 `--cast-contract` 的模拟合同，用真实 `qcp_conv_u64_s64`）。T11 由 w41 在工具 v1.23.3 里处理，**在它发布前，`gen_x86_unit.py` 里的 DEV ONLY 字符串替换只用于开发，不进正式门禁。**
- **s8 的 x86 wrapper 单元已经证完：** `dev/x86/u/s8w`（max/min/loadu/storeu/set1/load_tail/load_tail_safe/store_tail 八个函数，约 330 个 VC）：auto 115 个、manual 63 个全部有证明，**最终模式（`gen_proofs.py … final`，全是 `Qed`，无 `Admitted`/`admit`）下 `kernel_proof_auto.v`（306 s）、`kernel_proof_manual.v`（51 s）编译通过 rc=0**（日志 `scratch/final_manual.log`）。上轮留下的 7 个 store_tail VC 的解决办法：(a) 最后一个 `if` 的 Assert 里必须带 `output == output`（否则局部变量 `output` 的 cell 只出现在左端，VC 不可证）和 `(num_elements@pre & 1) != 0`（QCP 在 Assert 处丢弃分支条件）；(b) 引理 `tail_split_iff_s`/`tail_last_iff_s`（`--||--` 形式，用来改写右端的 `full op S' (tail S')`）、`st_keep_s`、`st_last_s(')`、`tinv_ge`；(c) 战术里不能让 `ltac:(x86_bits; lia)` 出现在带同名 `H` 的 match 里（改名 `Htin`），并且 `gen_proofs.py` 的头部要显式 `Require Import MpX86St MpX86StU`。
- **u8 的 x86 wrapper 单元：** `gen_x86_unit.py u8` 已改（u8 源码里的判断写成 `num_elements & (8 * sizeof(uint8_t))`，存 16 位用 `_mm_extract_epi16`），QCP 符号执行通过（336 个 VC）；`dev/mp/MpX86StU.v`（`scratch/gen_stu.py` 由 s8 版机械转换 + 手写 `store4_u/store2_u/store2_u'/store1_u`）已编译；战术里同时带 s8/u8 两套（`first [ … | … ]`）。u8w 的开发模式证明正在跑（`scratch/u8w_run.log`）。
- **u8 的 x86 wrapper 单元（`dev/x86/u/u8w`，336 个 VC）开发模式全部通过**（auto 116、manual 64，`xrun.py` 输出 0 个 FAILED）。u8 特有的处理：路径条件里是 `Z.land c (8 * sizeof(UCHAR))`（`x86_k1` 把 `Z.land c (k*1)` 改成 `Z.land c k`）；`set1` 的合同里 `char` 形参使 VC 变成 `x86_mm_set1_epi8 (signed_last_nbits v 8) = x86_mm_set1_epi8 v`（`MpX86Byte.v` 的 `set1_sl8`）；右分支里 QCP 不消去 `UCharArray.full x 0 nil`，用 `uc_full0_iff`；存 16 位用 `_mm_extract_epi16`（`ext16_eq`、`store2_u'`）。
- `dev/mp/MpX86Byte.v`（已编译）：kernel 要用的字节 lane 引理 `bsel_loadu`（`x86_mm_loadu_si128_b T i` 的第 k 字节 = `T[i+k] mod 256`）、`bsel_set1`、`bsel_max/min_epu8`、`s8 (bsel (max/min_epi8 A B) k) = max/min (s8 ..) (s8 ..)`，是 kernel 单元 chunk 引理（`mp_accz` 的逐字节模型）的底层。
- kernel 本体的探路：把工具输出的 kernel 接在 wrapper 后面、只给空合同，QCP 解析通过，停在第一个 `qcp_assert(output_pixels != 0)`（需要真合同）。尚未写 kernel 合同/Inv 的生成器（要仿 `dev/gen_rvv_unit.py`：外层 pixel 循环 Inv、第一遍与后续遍的 9 个指针槽、`c >= 16` 的 16 字节 chunk 循环 Inv、`c > 0` 的 tail 块），也没写 x86 版的 `chunk_lane_model`/`chunk_end`（用 `MpX86Byte` 把 `x86_store_bytes_s (max/min 树) 16` 逐字节对上 `mp_accz`）。
- 回归：战术改成 s8/u8 通用后重跑 s8w（还原 QCP 桩文件后）：auto 115 + manual 63，0 个 FAILED（`scratch/s8w_regress.log`）。u8w 只有开发模式结果，尚未做最终（`Qed`）模式编译；`scratch/{s8w,u8w}_{auto,manual}_stub.v` 是 QCP 原始桩文件备份（`gen_proofs.py … final` 会覆盖 `gen/` 里的两个文件）。
- 注意（QCP 行为）：重新运行 QCP 不会覆盖已有的 `kernel_proof_manual.v`（只在文件不存在时生成）；改注解后 VC 个数变化时要先删 `gen/`。

## 第 8 轮（2026-11-16，x86 单元起步）—— 进行中

**结论（本轮结束时）：未完成。** 仍无 s8/u8 ⇔ RVV 的等价性结论，没有桥、没有 `equivalent`、没有 `check.py`、没有包；没有后台进程遗留。本轮只做了 x86 一侧 s8 的 **wrapper 单元**：QCP 符号执行通过，约 320 个 VC 中 **auto 115 个全部、manual 56 个已有证明（开发模式，Qed 前的 admit 占位版），剩 7 个 `xnn_store_tail_s8_entail_wit_{2_1,2_2,3_1,3_2,4,5_1,5_2}`**（`dev/x86/u/s8w`，驱动 `python3 -I scratch/xrun.py dev/x86/u/s8w MpX86s8 - kernel_proof_auto kernel_proof_manual`，FAILED 行即未证项）。kernel 本体（9 路加载、max 树、clamp、存储、tail、pass 循环）的 x86 单元尚未写；u8 变体尚未生成；HVX 仍等 T9/库 v1.7.1。
- 下一步（按依赖）：(1) store_tail 剩余 7 个 VC：套用 `MpX86St.v` 的 `tinv_srli64/srli32`、`store4_s/store2_s/store1_s`、`tail_bytes_app_s`，需要一个 `full x (a+b) (L1++L2) --||-- full x a L1 ** full (x+a) b L2` 的等价引理来改写右端；(2) 把 s8 的 wrapper 证明复制成 u8（`gen_x86_unit.py u8` 已有分支，`MpX86St` 要补 `_u` 引理）；(3) x86 kernel 单元，复用 RVV 的 `mp_state` 模型；(4) 桥、`equivalent`、见证、`check.py`（含 `--alpha-rename-shadowed --brace-case-body --drop-vector-self-assign`、T11 规则到位后去掉 DEV ONLY 替换）。
- 本轮新增文件：`dev/x86/{gen_x86_unit.py,gen_proofs.py,x86_tac.py,qcp_x86.sh,strat/…}`、`dev/mp/{MpX86,MpX86Tac,MpX86Cell,MpX86Rel,MpX86St}.v`、`scratch/{xrun.py,cqx.py,gen_cell_lemmas.py,build_x86lib.py,build_x86strat.py}`；库的 x86/common Coq 文件被复制到 `dev/x86/{lib,common}` 并编译（原版未改）。

- 新增 T11（`REQUEST-TOOL.md`）：QCP 前端解析不了 `__attribute__((__always_inline__))`、`__attribute__((fallthrough));`、`__attribute__((__aligned__(16)))` 局部数组；规则工具需要出规则（开发期用 `dev/x86/gen_x86_unit.py` 的 DEV ONLY 替换绕过，正式门禁不能保留）。
- x86 单元（`dev/x86/gen_x86_unit.py <s8|u8> <dir> [--wrappers-only]`）：库 x86 头（带 `VEKTO_X86_BYTES_*` 与 `VEKTO_X86_MIXED_FULL`）+ 通用头 `common_contracts.h`（`unaligned_store_u16/u32`）+ 工具输出 + 注解。**s8 的 wrapper 部分（max/min/loadu/storeu/set1/load_tail/load_tail_safe/store_tail）QCP 符号执行通过，约 320 个 VC，kernel_goal.v 编译通过**（证明脚本尚未写）。
- 新策略（`dev/x86/strat/mp_arrays.strategies`，11 条，可靠性证明 `out/mp_arrays_strategy_proof.v` 编译通过，只用标准公理）：full⇄mixed_full(some_all)、mixed_full→undef_full、UIntArray full→undef、undef_full 拆出单字节 cell。
- 设计：库在 `VEKTO_X86_MIXED_FULL` 下所有 `_mm_load*` 都是 mixed 形式；wrapper 的合同用函数式（`x86_mm_loadu_si128_b` 等）写，wrapper 体的证明里完成 `full ⇄ mixed_full(some_all)` 与 `mix_rel_some_all` 的转换；`xnn_load_tail_safe` 的 padded 缓冲用 `some_pre` 部分初始化窗口，合同 Ensure 为 `exists R, mp_tail_rel(T,i,c,R)`（前 c 个字节等于源，其余字节任意）；`xnn_store_tail` 的合同 Ensure 为前 c 个字节 `mp_tail_bytes`。
- **进度（同一轮，晚些时候）：** s8 的 wrapper 单元（`dev/x86/u/s8w`，只有 wrapper，无 kernel）的 VC 证明脚本由 `dev/x86/gen_proofs.py` + `dev/x86/x86_tac.py` + `dev/mp/MpX86Tac.v`（战术）+ `dev/mp/MpX86Cell.v`（由 `scratch/gen_cell_lemmas.py` 生成的单元 carve/merge/padded 引理，Char 与 UChar 两个版本）+ `dev/mp/MpX86Rel.v`（`mp_tail_rel` 关系）生成，`scratch/xrun.py` 驱动。当前状态（开发模式，失败的 VC 以 `admit` 占位并打印 FAILED）：**auto 115 个全部通过；manual 63 个里 load_tail_safe 的 48 个全部通过（含 `exists R` 的最终合同、padded 窗口、15 路 fall-through 拷贝），loadu/load_tail 的返回 VC 通过；剩 store_tail 的 9 个 entail VC**（`mp_tinv` 的字节不变量：`unpackhi_epi64`、`srli_epi64 32`、`srli_epi32 16` 三次移位后寄存器的前 `c - s` 字节等于原寄存器第 `s` 字节起；`le_bytes_s` 与 `x86_store_bytes_s` 的拼接引理），以及 `xnn_load_tail_safe_s8_entail_wit_32` 的后 switch 算术（已加 `x86_norm`，待复测）。
- **store_tail 的数学部分（`dev/mp/MpX86St.v`，已编译，s8 版）：** `tinv_unpackhi`、`tinv_srli64`（`_mm_srli_epi64(v,32)`）、`tinv_srli32`（`_mm_srli_epi32(v,16)`）三个移位的字节不变量，`tail_bytes_app_s`（前 `s+j` 字节 = 前 `s` 字节拼 `j` 个字节），`store4_s`/`store2_s`/`store1_s`（`unaligned_store_u32/u16` 与单字节存储写出的字节 = 寄存器对应字节），`cvt_word*`、`mod16_byte`、`s8c_s8`。**还缺：** (a) 这些引理在 store_tail 的 9 个 entail VC 里的套用（需要把 `Z.land c 8/4/2/1` 用 `bits_cases` 分情况换成常数，再用 `full_merge_to_full` 合并 `full output_pre S ..` 与 `full output k ..`，并把 `Ptr |->` 局部变量 cell 的出现方式对上——wit_5 里 `&("output") # Ptr |-> output` 只出现在左端，需要看清是哪个析取分支）；(b) u8 版本的同类引理（`store*_u`、`tinv` 对 `_mm_max_epu8` 无关，只需 `x86_store_bytes_u`/`le_bytes_u`）；(c) kernel 单元本体。
- 经验（QCP VC 形态）：`entail_wit_N` 是 `A \/ B`，B 是 QCP 消去公共部分后的版本；B 里 `Zlength T = n` 之类需要的事实可能已随数组一起消去，此时要改证 A（`left`）——`x86_gen` 先试 `right` 再试 `left`。sepcon `**` 在 QCP 的 Coq 里左结合，引理的左端必须写成不带括号的平链，`sep_apply` 只能找到子项（单谓词引理最稳）。
- 下一步（旧）：证明 wrapper 的 VC（Coq 引理：`mp_tinv`、bits 引理、tail 字节拼接等，放 `dev/mp/MpX86*.v`）；然后 kernel 单元（9 路加载、max 树、clamp、存储、tail、pass 循环），接 RVV 单元用过的 `mp_state` 模型。

## 第 7 轮（2026-11-16，工具 v1.23.2：T10 已修，x86 两个预处理单元被工具接受）—— 进行中

- 工具 v1.23.2：`rvv_ptr_lower.py` sha256 `2dd02a1220e74add4c3f8bb05ca6164957f274d06ffed6383a5223e3738ffb24`（钉死）。x86/HVX 预处理单元的命令行固定为 `--isa <x86|hvx> --preprocessed --alpha-rename-shadowed --brace-case-body --drop-vector-self-assign`（`check.py` 与 ledger 都写这一串；RVV 不加）。
- `python3 -I scratch/x86pre.py --tool`：s8 rc=0（366 处改写）、u8 rc=0（367 处），无拒绝；输出 `x86pre/{s8,u8}/out/pre.normalized.c`（wrapper 与 kernel 都是 X-C 出参形式）。
- 下一步：x86 QCP 单元（wrapper 体证明 + kernel 证明，库 v1.7.0 的字 lane 字节模型），然后桥、`equivalent`、见证、`check.py`。HVX 等 T9/库 v1.7.1，T5 同。

## 第 6 轮（2026-11-16，工具 v1.23.1：T7、T8 已修）—— x86 还剩一条拒绝（T10），HVX 等 T9 裁定

- 工具 v1.23.1：`rvv_ptr_lower.py` sha256 `2b787342b96374644302c0ed2c471eb5ede9f49ddef867c1569379892cbc1c6c`（钉死；`check.py` 与 ledger 的命令行写 `--alpha-rename-shadowed --brace-case-body`，x86/HVX 预处理单元用；RVV 不加）。shim 已改回原版的匿名结构体写法（`scratch/mk_x86shim.py`）。
- x86 s8/u8 预处理单元（`scratch/x86pre.py --tool`）：T7、T8 通过，现在只剩一条 **R32 `self-assignment of the vector variable vacc`**——kernel 自己的 `#define xnn_pre_store_impl(x) x` 在预处理后展开成 `vacc = vacc;`，非预处理路径的 R55 看不到宏（T1 的预处理版）。**新请求 T10**（`REQUEST-TOOL.md`）：删除预处理单元里的自赋值语句。我不能改预处理输出。
- HVX：T9（9 个 `xnn_*` wrapper 的合同来源）监督者尚未裁定，预处理路径仍是 10 条 VECPARAM/VECRET；没有新进展。
- 门禁：`intrinsic_difftest` 与 `b1_scan` 要从一开始放进 `check.py`（参照 `w39-e2-qu8vprelu/work/pkg-vprelu/proof/check.py`）；还没写，因为 x86/HVX 的证明都还没有可用的单元。

## 第 5 轮（2026-11-15，工具 v1.23.0 / R59 到位后）—— 进行中，x86 与 HVX 仍被两条规则工具问题阻塞

**状态：** 仍无等价性结论。RVV 六个单元（第 4 轮）保持不变。**停在三个需要别人处理的点：T7（R59 比较器缺陷）、T8（R23 不支持 case 体里的 `*p++`）→ x86；T9（HVX wrapper 合同的来源，需要裁定）→ HVX；另 T5 仍未交付。**

1. **工具与 R59：** 仓库规则工具 v1.23.0，`rvv_ptr_lower.py` sha256 `2d897e3ab1c7ac969772c9b5b0f0e5818c121160388d4f9fbaa626503521455f`（钉死；ledger 与 `check.py` 要写 `--alpha-rename-shadowed`）。对四个单元（x86 s8/u8、HVX s8/u8）的非预处理输入：`python3 scratch/run_tool.py tool-run/v123`，rc=0，每个 83 条 R59 改名，无拒绝（与 w41 的测量一致；RVV 两个单元不加该开关，输出与 v1.22.0 相同）。输出在 `tool-run/v123/`。
2. **x86 走预处理单元路径（任务书的形式）：** `scratch/mk_x86shim.py` 生成 `dev/x86shim/`（假的系统头与 `src/xnnpack/{common,math,microparams}.h` 子集，真的 `unaligned.h`、`simd/{s8-sse41,u8-sse2}.h` 不 shim），`scratch/x86pre.py --tool` 预处理两个源（s8 437 行、u8 440 行）并跑工具。**两个源都被拒绝，新写了两条请求（`REQUEST-TOOL.md` 第三批）：**
   - **T7（工具缺陷）：** R59 在主文件含匿名结构体类型时报 `INTERNAL "R59 changed the binding structure"`：`ast_binding_signature` 里匿名结构体的类型名带被解析文件的路径（`pre.c` 与 `pre.r59.c`），改写前后不相等。最小复现 `scratch/t7t8/t7.c`（`python3 scratch/t7t8/run.py` 复跑：不加开关 rc=0，加开关 INTERNAL）；诊断用的工具副本只在 `scratch/tooldbg/`（不用于任何产出）。临时绕过：shim 里给 `struct xnn_s8_minmax_params` 的内层匿名结构体起名（布局不变，kernel 的 C 文本不变）；修复后改回原版写法。
   - **T8（缺规则）：** R23 拒绝 `case N:` 后无花括号的 `*d++ = *input++;`（`xnn_load_tail_safe_s8/u8` 的 15 路 switch 直通，每个 x86 变体 15 处）。最小复现 `scratch/t7t8/t8.c`。建议 R60：对 `CaseStmt/DefaultStmt` 的非复合子语句里 R23 能改写的 `*p++`，用 `{ 展开 }` 替换这一条语句（clang 里 `case 3: S1; S2;` 的 `CaseStmt` 只带 `S1`，直通语义不变）。
   **HVX 同样走不通预处理路径：** `scratch/mk_hvxshim.py --tool`（shim `dev/hvxshim/`）对两个 HVX 目标各给 10 条 `VECPARAM/VECRET` 拒绝（`xnn_max_s8/loadu_s8/storeu_s8/…` 头文件函数有向量形参/返回值，HVX 没有 X-C）。非预处理路径（`tool-run/v123/*-hvx`）rc=0，但这 9 个 `xnn_*` wrapper 成了无函数体、无合同的 op。**设计问题 T9（`REQUEST-TOOL.md`）：推荐由库维护者给这 9 个 wrapper 提供合同（平凡转发的走 INTRIN 合同换名 + 脚本检查，`load_tail/load_tail_safe/store_tail` 要带差分的审阅合同），请监督者裁定。**
   在 T8 之前 x86 单元不能往下走；HVX 目标的头文件（`s8-hvx.h`）里 `xnn_load_tail_safe_*` 用 `memcpy`，没有这个问题，但同样需要预处理路径、hexagon 的 shim 和库里缺的合同（REQUEST-INTRINSIC C 节），我还没做。
3. **T5（`qcp_conv_u64_s64`）：** 库 v1.7.0 里仍没有（`grep -rn qcp_conv_u64_s64 intrinsics-v1.7.0` 为空）。请求文本在 `REQUEST-INTRINSIC.md` H 节与 `REQUEST-TOOL.md` T5（规则 R-conv：把 `(ptrdiff_t) kernel_elements` 换成库函数），**仍有效，仍未交付**。因此六个 RVV 单元里用的是模拟合同（`--cast-contract`，仅开发用），**不得进入正式门禁**；正式包必须在 T5 交付后用库里的合同与工具输出重新生成并重证（证明脚本不依赖合同文本，只是 `kernel_goal.v` 里一处纯算术 VC 要重新过一遍）。
4. **下一步（按依赖）：** (a) 等 T8（规则 R60）与 T7（比较器）→ x86 s8/u8 单元：库合同 `_mm_*`（v1.7.0 已有）、`unaligned_store_u16/u32`、`_mm_extract_epi16`、`mixed_full` 载入；32 位字 lane 的字节模型；`xnn_load_tail_safe_*`、`xnn_store_tail_*` 的函数体证明；(b) HVX 的 shim 与单元（库缺项见 REQUEST-INTRINSIC C 节）；(c) bridge（`outputs_related` 输出数组逐字节相等）、`spec.c`（`equivalent`）、非空性见证、`check.py`（门禁逐条见任务书）；(d) T5 交付后重新生成 RVV 单元。

## 第 4 轮进度（2026-11-15，续跑）—— 已完成（RVV 六个单元的证明），见上

**结论（本轮结束时）：未完成，且 x86/HVX 两侧被一个需要监督者裁定的设计问题阻塞（T3）；RVV 目标侧六个单元（s8/u8 × VLEN 128/256/512）已在 QCP 层完整证毕。** 没有等价性结论（等价性需要 x86 源侧 + bridge + `equivalent` + 见证 + `check.py`，都未做）。

**本轮最终命令与结果（开发树 `dev/`，不是门禁运行；单元里 `qcp_conv_u64_s64` 仍是 T5 的模拟合同，所以这些单元不能进正式门禁）：**
- `python3 -I scratch/assemble_all.py s8-128 u8-128 s8-256 u8-256 s8-512 u8-512`（+ `scratch/check_assump.py <unit>`），每个单元：`kernel_goal.v` 编译，`kernel_proof_auto.v`（125 或 123 个引理，约 1020–1060 s）与 `kernel_proof_manual.v`（85，90–380 s）全部 `Qed`，QCP 的 `Module VC_Correctness : VC_Correct`（210 个引理，每个 VC 一个）编译通过；`Print Assumptions` 逐引理，axiom 并集 11 个，全部在 `assumptions-allowlist.STANDARD.txt`，无 `addr_of_arrow_field_inv`（`scratch/axiom_union.py`）。日志：`dev/u/<unit>/final/{kernel_proof_auto,kernel_proof_manual,check_assumptions}.log`、`assemble.out`。rc 全为 0（`scratch/assemble_all*.out`）。
- B1 扫描：`python3 -I build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py --list dev/u/*/final/kernel_goal.v`：6 个文件、2298 个 VC、40080 个左端点对点原子，**0 个 VC 在同一地址上有重复原子**。
- VLEN256/512 单元一度写死 `vsl_ok(32, vf)`（VLEN128 的 VLMAX），库的 vsetvl 合同要求 `vsl_ok(VLMAX, vf)`（256 是 64），生成器已改成按 VLEN 取值；相应的 4 个 auto VC（`partial_solve_wit_3/26/28/51`）是这个原因，不是证明难。
- 第一次整批 auto（旧战术）曾在 `partial_solve_wit_22/24/49/50`（`UCharArray.full |-- undef_full` 的 vacc 出参）与 `3/28`、`safety_wit_24`（缺 `mp_ctx` 数值事实）上失败，已在战术里补上（见下）；当时 `auto_one.py` 的短名 bug 曾给出假的 "ok"，已改正并用完整 Qed 编译验证。

**阻塞与建议（需要监督者裁定，我先给出推荐方案再停在这里）：** x86 源（`impl/`，不可改）与 HVX 目标（上游模板实例化）在嵌套块里重声明 `i0..i8, o, c`，在 QCP 里使 VC 不可证（详见第 4 轮第 1 条与 `REQUEST-TOOL.md` T3 更新）。**推荐：规则工具加 alpha 改名规则（T3-a）。** 在得到裁定前不能开始 x86/HVX 单元的证明；也不能由我写临时改写脚本或手改源（硬性要求 1）。得到规则后的计划：x86 s8/u8（`mixed_full` 载入、16 字节块 + 尾部）、HVX s8/u8，沿用本轮的 Coq 库（`MpChunk*`/`MpPix`/`MpChunkU*`）和生成器；再做 bridge（`outputs_related` 为输出数组逐字节相等）、`spec.c`（`equivalent`）、非空性见证、`check.py`（门禁要求逐条见任务书）。另需 T5（`qcp_conv_u64_s64`）交付后去掉 `--cast-contract`。

**RVV 合同里目前的前提（等合同定稿后登记到 `ledger.json`/CONDITIONS，现在只是清单）：** C-018 复用（输出数组与输入表、源字节数组分离，理由"我们自己的选择：池化没有原地调用"，QCP 里体现为三个独立的堆资源）；`output_pixels != 0 && channels != 0`（只在 Require 里写，源里是 `assert`）；输入表为单个数组 `T`、源字节为单个数组 `F`（行窗口 `fb <= addr && addr + C + w <= fb + |F|`，`w` 对 RVV 为 0；x86/HVX 的 C-032 over-read 窗口以后用 `w`）；`input_increment == 8*step`、`output_increment == oinc`；地址界 `0 <= input && input + |T|*8 < 2^62`、`0 <= output && output + |Out| < 2^62`（第一版误写成 64 倍，已改正）、`mp_ctx` 里的各数值上界（均 ≤ 2^62）；u8：源字节列表在 0..255（`mp_ctxu`，只是把 `UCharArray` 内容表示成字节列表）；环境前提：RVV `vstart = 0`、`vsetvl` 采用 RVV 1.0 的非确定三段模型（尾部任意）、VLEN 128/256/512。

1. **重要发现（修正第 3 轮补充 1 的"同名遮蔽不报错"判断）：同名局部变量遮蔽在整核里造成不可证的 VC。** 后续遍（`for` 体）重新声明了与第一遍同名的 `i0..i8, o, c`（源的写法，目标照搬）。QCP 的内存格按变量名命名（`&("i0")`），外层 `i0..c` 的格在 `for` 体内仍然存在、被内层遮蔽后在 Assert 里无法再命名；for 体第一个 Assert 之后每条 VC 的左端都带 1–11 个右端没有的格（QCP 的逻辑不是仿射的，不能丢），第一个 Assert 本身（`entail_wit_23`）左端带 11 个格而右端没有。`scratch/vc_shape2.py`/`vc_locals.py` 扫描 goal 文件可以复现（旧单元 `dev/u/old-s8-128-attempt3`）。把外层格写进 Assert 也不行（遮蔽后无法再命名，且同一地址出现两个同名格有空真风险，同 B1 的性质）。
   - **处置（目标是我们自己写的，改名是纯词法的 alpha 改名，行为不变）：** RVV 目标后续遍的局部变量改名 `j0..j8, p, d`（`scratch/rename_later_pass.py`，旧版留在 `scratch/old-targets-attempt3/`，旧工具输出 `scratch/old-tool-run-v122-attempt3/`）。工具 v1.22.0 重新跑过六个单元，rc=0，无拒绝。生成器相应改成：for 体内的所有 Assert/Inv 把第一遍的 `i0..i8, o, c` 列成 `undef_data_at`（它们的值已死），内层变量用 `j*`。结果：全部 entail VC 的左右两端局部格平衡（`scratch/vc_shape2.py`）。
   - **目标第 4 版重新差分已通过：** `python3 -I difftest/run_dt.py --run-dir logs/dt-final3 --seeds 1,2,3 --cases 3000`，`logs/dt-final3/summary.json` `passed=true`、`errors=[]`（与 dt-final2 同口径：3 种子 × 3000 例 × 2 变体 × 全部配置）。`ledger.json` 里 RVV 目标的哈希在包化时重生成。
   - **对 x86 一侧的含义（需要监督者裁定/T3）：** x86 源（`impl/`，不可改）的第二遍及以后同样在嵌套块里重声明 `i0..i8, o, c`（工具输出里可见 `const … i0 = …` 的重复声明）。x86 单元大概率遇到同样的问题，而那里不能改名，只能靠规则工具的 alpha 改名（T3）。这就是 PLAN/REQUEST-TOOL 里"T3 只在小单元需要时才提"的条件，已满足。我会在做 x86 单元时先用最小复现确认再正式提 T3（目前 RVV 侧用改名绕开，HVX 模板生成的代码没有这个结构，先看）。
2. **QCP 对 Assert 的语义（本轮实测，影响所有后续单元的写法）：**
   - Assert/Inv 之前已存在、在后面又被写入的局部变量（有"内存格"）必须在每个 Assert 里**以空间断言列出**：`undef_data_at(&x, void *)`。用纯等式 `x == x` 或 `x == 值` 不能消去格（`x == 值` 只是一个纯事实，格留在 VC 左端，右端没有 → 不可证）。
   - **undef 格不能变回 store 格**：Inv 里写 `i0 == i0`（含值的格）时，回边处左端是 undef 格（因为 Assert 里只能用 undef 弱化），`undef → EX v. store` 不可证（entail_wit_44）。所以 for 循环的 Inv 也用 `undef_data_at` 列第一遍的死局部变量（`i0..i8, o, c`）；store → undef 的弱化 QCP 内部会自动匹配（第二析取支两端格数都变成 0）。
   - 局部变量的值（如 `ij`）在声明时赋初值的写法（`const T* ij = *i`）不产生格，用纯等式 `ij == Znth(...)` 即可；先声明后赋值的（`const T* ij; if (..) ij = ...`）要用 `undef_data_at`。
   - QCP 不会把 Require 里关于入口变量的纯事实带过 Assert；每个 Assert/Inv 要重述：`0 <= input@pre && input@pre + Zlength(T) < 2^62 && 0 <= output@pre && output@pre + Zlength(Out) < 2^62`（指针型程序变量上的 `p + n` 在注解里是**按元素大小缩放**的，`input@pre + Zlength(T)` 即字节界 `input + 8*|T|`；第一版写成 `8 * Zlength(T)` 是 64 倍，已改正）。证明 `entail_wit_45`（指针前进不回绕）需要这些界。
3. **RVV s8 VLEN128 单元（第 4 版目标）：全部手证 VC 已用 Qed 证完（逐个编译）：**
   - 第一遍指针格 `entail_wit_1..18`、后续遍指针格 `23..40`（26 个）、chunk 顶部的地址事实与 carve `19/20`、chunk 尾的 lane 等式与 uncarve `21`、for 的 Inv 进入 `22_1/22_2`（`22_2` 是 K ≥ 2^63 的矛盾支）、后续遍 `41/42/43/44/45`、`safety_wit_23/24/46`、`return_wit_1`。
   - 新增 Coq 库（`dev/mp/`，均无 Admitted）：`MpChunk.v`（`chunk_vec`、`chunk_lane`：九个 vle、max 树、vmax.vx lo、vmin.vx hi、vse 的逐 lane 值 = 模型的限幅 max 树）、`MpChunk2.v`（`chunk_lane_model0`、`chunk_end0`：lane 值 = `mp_accz … 0`，输出数组重组 `state_step` + `char_uncarve`）、`MpChunk3.v`（后续遍多一个 vprev 操作数：`tree_vec`、`chunk_vec1`、`chunk_lane1`）、`MpChunk4.v`（`accz_succ'`、`accz_range`、`chunk_lane_model1`、`chunk_end1`）、`MpPix.v`（像素末尾：`g = mp_nx K`、指针前进不回绕 `pix_input/pix_output/pix_inoff`、`pix_handover`）、`MpLemmas2.v` 增补（`addr_wrap`、`state_prev`、`ctx_K_le`、`ctx_T_bound`）。
   - 难点记录：QCP 的 `match goal` 里 body 失败会回溯，最终只报 "No matching clauses"（真正失败的是 `exact` 里的 `lia`）；`Ltac` 里 `or_intror ltac:(lia)` 的 expected type 未定，必须传显式证明。
4. **auto VC：** 第 4 次整批运行（旧单元，1308 s）剩 7 个失败：`safety_wit_24`（现已手证）、`partial_solve_wit_3/22/24/28/49/50`；单元修改后在新单元上重跑中（`dev/u/s8-128/auto_try5.log`）。
5. **u8 的做法：** 目标由 s8 目标机械派生（`derive_u8.sh`）；单元生成器按变体用 `UCharArray`、`mp_ctxu`（`mp_ctx` 加"源字节在 0..255"，`MpModel2.v`；这只是把 UCharArray 内容表示成字节列表，不收窄输入域）；Coq 库 `MpChunkU/U2/U3.v` 是 u8 孪生（`chunk_vecu`、`chunk_lane_model0u/1u`、`chunk_end0u/1u`，同样无 Admitted）；手证战术由 s8 战术按固定文本映射得到（`dev/varutil.py::tac_u`）。u8/VLEN128 批量证明运行中。
6. **auto VC 的最后一批问题（2026-11-15 续跑）：** 之前 `scratch/auto_one.py` 用短名调用，`gen_auto.py` 要完整名，结果生成 0 条、误报 ok；已改正。真实情况：7 个失败里 3 个（`partial_solve_wit_3/28`、`safety_wit_24`）缺的是 `mp_ctx` 的数值事实（`0 < channels` 等被藏在 `mp_ctx` 里，lia 看不到）→ auto 战术前加 `try ctxu_split; try ctx_pose; try ctx_K_pose`；4 个（`partial_solve_wit_22/24/49/50`）是 `UCharArray.full |-- UCharArray.undef_full`（vacc 作为 `copy` 的出参）→ 战术末尾加 `try (apply UCharArray.full_to_undef_full)`（`CharArray` 同）。另外 QCP 的 `VC_Correct` 要求 210 个引理：125 个 auto + 62 个 entail + 47 个 `partial_solve_*_pure`（QCP 留给用户的行窗口纯子目标，`gen_auto.py` 现在也生成，`kernel_proof_pure_gen.v`，45/47 直接通过，其余两个加了 `ctx_pose` 后通过）+ `safety_wit_23/46` + `return_wit_1`。`scratch/assemble_unit.py` 把全部引理拼成 QCP 的 `kernel_proof_auto.v`/`kernel_proof_manual.v` 并编译 `kernel_goal_check.v`（`Print Assumptions`）；六个单元 `scratch/assemble_all.py` 并行运行中，结果写进 `dev/u/<unit>/assemble.out`。
7. **RVV VLEN128 两个单元（s8、u8）已在 QCP 层完整证毕（2026-11-15）：** `scratch/assemble_unit.py <unit> --run` 把 210 个引理拼成 QCP 的 `kernel_proof_auto.v`（125，1055 s）与 `kernel_proof_manual.v`（85，97–382 s）全部 `Qed`，`kernel_goal_check.v` 里 `Module VC_Correctness : VC_Correct` 编译通过（QCP 自己的"每个 VC 都有证明"的模块检查）；`scratch/check_assump.py` 对 210 个引理逐个 `Print Assumptions`，并集为 `CNotation.{sizeof_struct/union/enum/alias_type, eval_addr_expr, eval_addr_expr_congr, LE_arrow_field_congr, RE_addr_of_congr, rvalue_expr_equiv}`、`Snaive_C_Rules64.eval_addr`、`functional_extensionality_dep`，**全部在 `assumptions-allowlist.STANDARD.txt` 里，没有 `addr_of_arrow_field_inv`**（日志 `dev/u/{s8,u8}-128/final/check_assumptions.log`）。注意这是**目标侧（RVV 核）对共享模型 `mp_runz` 的函数正确性**，不是等价性；等价性还需要 x86 源一侧（被 T3 阻塞）与 bridge/`equivalent`。
8. **剩余：** auto VC 收尾；u8 与 VLEN 256/512 的批量证明；HVX、x86；包化（bridge/`equivalent`/见证/`check.py`）；T5/T3 请求的跟进。

## 第 3 轮进度（2026-11-14，库 v1.7.0 + 工具 v1.22.0 到位后）—— 进行中，未完成

**状态：** 证明尚未完成，没有等价性结论。本节记录已完成项，每完成一项更新。

### 已完成
1. **库与工具钉住：** 库 `intrinsics-v1.7.0`（`SHA256SUMS` sha256 `bcf4224741e6dafa…`），规则工具仓库 v1.22.0（`rvv_ptr_lower.py` `90b6d7eceb7287a1…`，`config.json` `40a202515254dfa3…`）。
2. **规则工具对六个单元的结果**（`scratch/run_tool.py`，输出 `tool-run/v122/<unit>/`）：x86 s8、u8：rc=0，改写 R56×38、R55×4、R48×16、R23×4、R27×2、R15×2、R29×8、R31×88，无拒绝（T1、T2 已解决）；HVX s8、u8：rc=0，无拒绝；RVV s8、u8：见下（目标第 3 版）rc=0，rewrites=61，无拒绝。
3. **RVV 目标重新冻结（第 3 版）：** 前两版被工具拒绝（第 1 版：后续遍用赋值而不是声明，R23；第 2 版：`const int8_t *` 与 `const signed char *` 签名拼写不一致，TYPE，因为 `o` 是非 const 指针，隐式转换后的拼写不同）。第 3 版：后续遍照搬源的声明写法，读回输出处写 `(const int8_t*) o`（同值，只为给工具一个签名拼写）。**目标 C 内容只增加这个显式 const 转换。** 新冻结文件的哈希在 `ledger.json`；对第 3 版重新跑了完整差分：`logs/dt-final2/summary.json` `passed=true`（3 种子 × 3000 例 × 2 变体 × 20 配置，无信号重试，与 dt-final1 同口径）。生成尝试记录（含失败原因）写进 `ledger.json::target_generation`。
4. **QCP 探针（`scratch/qp1/`）：**
   - `*i`（局部游标指针解引用）在只有 `PtrArray::full(input, n, T)` 时 QCP 报 "cannot read memory through this pointer"（`ptr3`）；`input[0]` 可以（`ptr2`）；游标 `i[0]` 加 Assert 里的 `PtrArray::full(i,…)` 可以（`ptr4`）；`*i` 加 Assert 把 cell 拆成 `store(i, void *, Znth(0,T,0)) * PtrArray::full(i + 1, n - 1, sublist(1, n, T))` 可以（`ptr6`，rc=0）。结论：工具输出里的 `*i; i += 1` 需要在每次读指针前用 Assert 展开 cell（脚本生成）。
   - QCP 接受带直通的 `switch`（`scratch/switch-probe`）。
5. **难点调研（设计）：** 参考包是 w08 f32-ibilinear（同样是指针表加单个只读源数组，C-008/C-013/C-014 已批准），其 `spec.c` 形式、`PtrArray` 策略、`ib_run/ib_state` 状态函数可直接仿造；规则工具的 R58（`--do-while-normalise`）准备在需要时使用（QCP-006 风险）。

### 第 3 轮补充（QCP 前端阶段的发现，2026-11-14）
- **阻塞（已提交请求）：QCP-017。** 三个 kernel 都有 `for (ptrdiff_t k = (ptrdiff_t) kernel_elements - 9; …)`，QCP 对 u64→s64 转换报 `Constant size is too large`，不生成 goal。源码不能改（不是 bug 修复）。已写 `REQUEST-TOOL.md` T5（规则 R-conv：显式转换换成统一库函数 `qcp_conv_u64_s64`）和 `REQUEST-INTRINSIC.md` H（该函数的合同文本，我在 `scratch/qp1/skel3.c` 里验证了合同文本能被 QCP 前端解析；2^64 字面量不能写，写成两个 2^63 相减）。在工具与库提供之前，开发单元用同文本合同手工模拟（`dev/gen_rvv_unit.py --cast-contract`，仅开发用，不入包）。
- **QCP 前端事实：** `Inv Assert` 必须在 `for` 之前、do-while 的 `}` 与 `while` 之间；`for` 头里声明的变量可以在 Inv 里写；每个 Assert/Inv 必须提到所有可见局部变量（含未赋值的，用 `x == x`）；`where` 子句里的左端名字与程序变量同名会冲突（`n`），所以 vle 调用只绑 `b`；`store(i, void *, …)` 才能让 QCP 解引用指针游标；`CharArray::full → undef_full` 没有自动转换，要用策略（`dev/strat/mp_arrays.strategies`，仿 w08 的 `uint_full_undef.strategies`）；被调函数的前置条件里的纯事实（如 `c != 0`）必须在 Require 里直接写出，不能藏在 Coq 谓词 `mp_ctx(…)` 里。
- **嵌套作用域同名变量（T3 的预警）：** 小实验 `scratch/qp1/shadow1.c`：内层 Assert 不提外层被遮蔽的变量，QCP 不报错（rc=0）。所以本包暂时不需要 T3；如果整核出现 rc=139 再回头处理。
- **Coq 模型：** `dev/MpModel.v`（槽位、max 树、逐遍状态 `mp_state`、`mp_runz`）、`dev/MpModel2.v`（`mp_ctx` 数值前提）已编译通过。
- **开发单元：** `dev/gen_rvv_unit.py` 生成 RVV s8 VLEN128 的带注解单元（`dev/u/s8-128/kernel.c`，库头文件逐字节、前端、工具输出加注释）；QCP 前端通过，符号执行第一次整核运行正在进行（`dev/qcp_unit.sh`，timeout 900 s）。

### 第 3 轮补充 2（2026-11-14 晚，续跑后）
- **QCP 符号执行卡死的根因找到并解决：** 开发单元里 Assert/Inv 含两个变量相乘（`step * (output_pixels@pre - output_pixels)`、`oinc * …`、`input_pixel_stride@pre * …`），QCP 的算术求解器在非线性项上不收敛（0 秒的 `entry`/`loop-i` 截断单元通过，加了一条含乘积的 Assert 就 >15 分钟；逐条剔除、分组剔除都不能消除，只有换掉乘积才行）。做法：乘积藏进不透明函数 `mp_mul(a, b)`（`MpModel2.v` 里的 `Definition mp_mul (a b : Z) := a * b`），生成器后处理成 `mp_mul(step, (output_pixels@pre - output_pixels))`。结果：**RVV s8 VLEN128 整核符号执行 29 s，`Successfully finished symbolic execution`**（`dev/u/s8-128/qcp.log`）；第一个 chunk 循环的截断单元 13 s。
- **VC 规模（`scratch/vc_stats.py`）：** 414 个 VC 定义（49 safety、28+若干 entail、51 个 partial_solve 的 pure/aux 两半、split_goal 子目标）；`kernel_proof_auto.v` 125 个桩，`kernel_proof_manual.v` 242 个桩（其中 85 个 Admitted 桩要手证）；goal 文件 3.1 MB。
- **仍用模拟合同：** 开发单元用 `qcp_conv_u64_s64` 的同文本合同模拟 T5 请求（未收到工具/库回复，`rvv_ptr_lower` 仍是 v1.22.0，库仍是 v1.7.0）。
- **参考：** w33-e2-x32unpool 已走通同类（指针表加 do-while 的 RVV 单元，VLEN256 整核 < 1 分钟，24 个 auto VC 已用 Qed 证完），它的策略文件/生成器/战术（`w33-e2-x32unpool/work/dev/`）是我下一步复用的来源。

### 第 3 轮补充 3（2026-11-14 夜）：证明基础设施（RVV s8 VLEN128 先行）
- **目录：** `dev/`（开发树，未进包）：`gen_rvv_unit.py`（单元生成器）、`qcp_unit.sh`（gcc -E + QCP）、`gen_auto.py`（auto VC 的证明生成）、`gen_structs.py`（本地向量变量的 `UndefStructPred`）、`strat/mp_arrays.strategies`（Char/UChar 的 full→undef 策略，StrategyCheck 生成的目标 + 我写的证明，`Print Assumptions` 只有 sizeof 参数与 propext/funext）、`mp/`（Coq：`MpModel.v` 模型、`MpModel2.v` 数值前提与 `mp_mul`、`MpLemmas.v` 列表与 `mp_write` 引理、`MpLemmas2.v` 输出状态引理、`MpArr.v` 字节数组 carve/uncarve、`MpPtr.v` 指针表 cell 的 expose/merge、`MpTac.v` 通用战术）。以上 Coq 文件全部编译通过、没有 Admitted；已证：`mp_write` 的长度/逐点/写两次引理，`run_length/base_length/state_length`，`state_0_0`（`mp_state p 0 0 = mp_runz p`）、`state_t_0`（遍间衔接）、`state_end`（像素结束：`mp_state p nx C = mp_runz (p+1)`）、`state_step`（chunk 步进：窗口之外不变、窗口里是新值）、`char/uchar_carve_undef/full`、`char/uchar_uncarve`、`ptr_expose`、`ptr_merge`。
- **RVV s8 VLEN128 单元：** 符号执行 30 s；`kernel_goal.v` 20 s 编译通过；auto 的 125 个 VC 用通用战术先试，第一版有 42 个失败（都是 `partial_solve_wit_32..50`：vprev 读回那一支，原因是目标里 `channels_pre - (channels_pre - (channels_pre - c))` 与 `channels_pre - c` 句法不同，以及局部向量的 `UndefStructPred` 没展开）；战术改为 `entailer!` 在先、再 `vc_sub3`（`a-(a-(a-c)) = a-c`）、再展开结构谓词加 `csimpl`，对 wit_38 单条验证通过；整批重跑中。
- **VC 的结构：** 真正要证明的是 125 个 auto + 约 85 个 manual（entail_wit 的第二个析取支，其余 `split_goal` 是可选子目标）；manual 里的 entail 分为：指针 cell 的 expose/merge（每槽一对，共 36 个）、chunk 顶部的 carve、chunk 尾部的 uncarve 加 lane 等式、pass 与 pixel 的 Inv（用 `state_t_0`/`state_end`）、return。
### 第 3 轮补充 4（2026-11-14 深夜）：手证 VC 的做法与交接说明（RVV s8 VLEN128 先行）
**复现入口（全部在 `dev/`，开发树；包化是后面的事）：**
1. 单元：`python3 -I dev/gen_rvv_unit.py s8 128 dev/u/s8-128 --cast-contract`（`--cast-contract` 模拟 T5 的 `qcp_conv_u64_s64`，等工具和库交付后去掉）；`sh dev/qcp_unit.sh dev/u/s8-128 Rvv128 600`（30 s）。
2. Coq 开发库：`sh scratch/build_dev.sh`（RvvModel、RvvArray、MpModel、MpModel2、MpLemmas，约 20 s）；另需编译 `dev/mp/{MpLemmas2,MpArr,MpPtr,MpTac,MpTac2}.v` 与 `dev/rvvmodel/Rvv128/Structs.v`、`dev/strat/out/mp_arrays_strategy_goal.v`/`_proof.v`（用 `scratch/cqd.py`/`scratch/cqu.sh`）。`scratch/cqu.sh s8-128 Rvv128 kernel_goal.v` 编译 goal（20 s）。
3. auto VC：`python3 -I dev/gen_auto.py dev/u/s8-128/gen Rvv128 dev` 生成 `kernel_proof_auto_gen.v`（dev 模式，失败处留 `admit` 并打印 `FAILED`），再 `sh scratch/cqu.sh s8-128 Rvv128 kernel_proof_auto_gen.v 3000`（约 14 分钟）；`... show <vc 全名>` 只编译一条并打印剩余目标。战术：`entailer!`、`vc_sub3`、展开 `UndefStructPredv*` 加 `csimpl`、`vc_loop`；vle 的行窗口界用 `rows_inst`（来自 `mp_ctx` 的 `mp_rows_ok`）+ `ent_range` + `nx_bound` 事先实例化 9 个槽位。第一轮的失败只在 `partial_solve_wit_12/22/24/28–37/49/50`；加了行窗口实例化后 wit_29 通过，整批第 3 次运行进行中（`dev/u/s8-128/auto_try3.log`）。
4. 手证 VC（entail/return）：`python3 -I scratch/mkmanual.py dev/u/s8-128/gen <vc 名> <tactic 文件>`（加第 4 个参数 `show` 则以 Admitted 结尾只看目标），再 `sh scratch/cqu.sh s8-128 Rvv128 try_manual.v`。已用 Qed 证完：`entail_wit_1`（像素 0 的状态 `mp_state … 0 0 0 = Out`、cell 0 的 expose）、`entail_wit_2`（槽 0 之后的 merge）、`entail_wit_3`（槽 1 的 expose）；模板见 `scratch/t1.tac`、`t2.tac`、`t3.tac`。
5. **QCP 路径条件被丢的陷阱：** `if` 的取分支条件在后面 join 点的 VC 里会丢（`entail_wit_4_1` 里没有 `1 < kernel_elements_pre`，导致 `mp_ent` 的等式不可证）。对策：在分支内的 expose Assert 里把分支条件写成纯合取项（生成器已加）。
6. 局部未赋值指针变量在 Assert 里要写成 `undef_data_at(&i1, void *)`（写 `i1 == i1` 会产生不可证的 `undef → EX v` 蕴含）。

**已证引理（`dev/mp/*.v`，均无 Admitted）：** 见补充 3；另有 `sl8_nv`（`signed_last_nbits x 8 = mp_nv 1 x`）、`ul8_nv`、`ctx_table`、`ctx_K`、`rows_inst`、`ent_range`、`nx_bound`、`sub3`、`vsl_le`。

**VC 构成（RVV s8 VLEN128）：** auto 125 个（第一轮 83 个直接通过，余下按上面的战术补）；manual 85 个：2 个 safety（`k - 9` 的 INT64 界）、20 个 vle 行窗口的 pure 子目标（`partial_solve_*_pure`）、63 个 entail（每槽 expose/merge 共约 36 个，剩余是 chunk 的 carve/uncarve、`entail_wit_19..22` 的指针更新与 lane 等式、`return_wit_1`）。

**尚未完成（诚实记录）：** 手证 VC 只证了 3 个；lane 等式（chunk 尾 `rv_vse_s8_list n V = mp_gen n …`，需要逐 lane 引理）还没开始写；u8 和 VLEN 256/512、HVX、x86、bridge/`equivalent`/见证/`check.py` 都没做；T5（`qcp_conv_u64_s64`）还是模拟合同，没有拿到工具和库的交付，所以目前所有单元都不能进正式门禁。
### 下一步（按顺序）
(a) 写 Coq 模型（`MpModel.v`：槽位、max 树、clamp、逐遍状态 `mp_state`、`mp_run`）与 RVV s8 VLEN128 的合同和不变式，先让 QCP 符号执行通过，量 VC 数；(b) 证 VC；(c) 推广到 u8 与 VLEN 256/512；(d) HVX；(e) x86；(f) bridge/`equivalent`/见证/门禁。每一步的结论更新到本节。

---

## 当前状态（第 2 轮，2026-11-14）

**未完成。** 按监督者 11-13 的裁定（D1–D5 全部批准），做了不依赖库 v1.7.0 / 工具 v1.22.0 的部分：原版冻结、两个目标冻结、对真实 scalar kernel 与 x86 源的差分测试通过、观察关系。证明部分等库与工具发布后再做，现在没有任何等价性证明结论。

### 本轮完成

1. **原版冻结：** `impl/` 逐字节拷贝 XNNPACK `867d5a34` 的 x86 源、scalar 源、simd 头文件、模板（`impl-sha256.json`，拷贝时与原文件逐字节核对）。
2. **RVV 目标**（手写，D1：9 个指针加前一遍输出，`k -= 9`）：`targets/s8-maxpool-9p-minmax-rvv-u2v.c`、`targets/u8-…`（u8 由 s8 经固定的 sed 映射得到，映射写在 ledger）。LMUL=m2。没有遮蔽同名变量（后续遍里复用外层 `i0…i8`、`o`、`c`，不再重新声明），这与 x86 源的写法不同，为的是不依赖 T3；算法与遍结构不变。
3. **HVX 目标**（D2：上游模板不改，实例化）：`targets/s8-maxpool-9p-minmax-hvx-u128.c`、`targets/u8-…`。命令：`cd benchmark/XNNPACK && PYTHONDONTWRITEBYTECODE=1 python3 tools/xngen src/f32-maxpool/maxpool.c.in -D DATATYPE={s8|u8} -D ARCH=hvx -D SIMD_SIZE=128 -o <work>/targets/…`（rc=0；注意不能加 `python3 -I`，xngen 要 import 同目录的 `xnncommon`）。与 x86 源逐行比较：除内核名里的 ISA、向量宽度常数、simd 头文件名外无差别。文件哈希在 `ledger.json::target_generation`。
4. **差分测试**（`difftest/mp_dt.c` + `difftest/run_dt.py`）：
   - 每次由脚本重新构建并运行。每个变体 20 个运行配置：原版 x86 源（gcc -O2，以及 ASAN+UBSAN）、原版 x86 scalar（-O2 与 ASAN+UBSAN）、RVV 目标（VLEN 128/256/512 × qemu 7.2 / qemu 11.1.3 / qemu 7.2 `rvv_ta_all_1s`）、原版 scalar 在 RVV QEMU 上、HVX 目标（qemu-hexagon 7.2 v67；11.1.3 v68、v73）、原版 scalar 在 hexagon 上。
   - 判据：每个运行 `bad=0`（对独立参考模型：指针表、每像素对 `max(K,1)` 行取 max、clamp；比较**整个输出区间含像素间空隙和前后各 256 字节护栏**），且所有运行的逐用例输出哈希与原版 scalar 参考运行**逐字节相同**。
   - `exact` 模式：输入行区、指针表、输出都贴着 PROT_NONE 页放置，RVV 与 scalar 多读多写一个字节就会崩溃；x86 源与 HVX（声明了 `XNN_OOB_READS`）用 `pad` 模式。
   - 结果：`logs/dt-final1/summary.json`，`passed=true`，`errors=[]`；3 个种子 × 3000 例 × 2 变体，每变体 20 个配置，共 360000 次用例运行（s8 与 u8 各 9000 个用例）。**没有 `--update*` 开关**，运行目录事先不存在。
   - 覆盖（`logs/dt-final1/coverage.json`，每变体 9000 例）：K=0 360；K≥10（有后续遍）5366；K≥19 3251；K≥28 1779；C<16 1458；C 在 16..127 且有尾部 28891 次计数；C≥128 3414；C≥256 959；lo>hi 约 410；参数超出 8 位范围约 330–380；输出像素重叠（oinc<C）1035；输出有空隙 7506；P≥2 6820。
   - 阴性对照：`logs/dt-mutants/`：对 RVV 目标去掉第一遍的下限 clamp、对 HVX 目标把 `vacc` 的 max 树改错，两个目标在所有配置上都被抓住（50 项错误，s8 `bad=43/45`，u8 `bad=31/41`）。
   - **QEMU 7.2 偶发段错误：** 阴性对照那次运行里，未改动的 scalar 在 qemu-riscv64 7.2 VLEN256 上死于 SIGSEGV（rc=-11）一次；同二进制同参数重复 8 次×3 个 VLEN×(7.2、11.1.3) 全部 rc=0（`scratch/flaky_q72.py`，`logs/flaky_q72.log`）。驱动对"被信号杀死的模拟运行"最多重试 3 次并记录（`signal_retries`），输出错误或非零退出码绝不重试。最终运行没有任何重试。
5. **观察关系：** `spec/observation.v`：输出区间是 `list (option Z)`（`Some b` 写过的字节，`None` 未写过的空隙），`outputs_related` 是逐格相等。不放宽。
6. **ledger.json：** 记录冻结的源与目标哈希、HVX 生成命令、目标生成尝试（各 1 次，首次即通过）、差分运行路径。

### 对 PLAN 的更正
PLAN §2.1、§4 写的 `params->scalar.min/max` 是 `int8_t`，**实际是 `int32_t`（s8）/`uint32_t`（u8）**（`src/xnnpack/microparams.h:135–146`）。源与目标都经 `xnn_set1_*(int8_t)` / `int8_t output_min = params->scalar.min` 做隐式转换，范围外的值按实现定义的回绕处理（两侧相同）；差分里包含这类用例。spec 里参数域应写成 32 位值，转换在两侧各做一次；不新增条件。

### 发现
- 到目前为止没有原版不等价：源、scalar、RVV、HVX 在全部用例（含 K=0、重叠输出像素、lo>hi、越界 8 位参数）上逐字节一致。这是差分证据，不是证明。
- 目标 RVV 在 exact 模式下不越读，scalar 也不越读；x86 源与 HVX 越读由 `XNN_OOB_READS` 允许，与 C-032 的口径一致（没有 exact 对这两个的结论）。

### 等待项（与第 1 轮相同）
库 v1.7.0（x86/HVX 的 `mixed_full`、`_mm_extract_epi16`、HVX max/min/vsplat/memcpy、RVV `vv`）、规则工具 v1.22.0（T1、T2）。到位后：重新生成各单元、整核符号执行小单元试验、写 spec.c / bridge / check.py。仓库里目前仍是库 v1.6.7 目录和工具 v1.21.0，**尚未收到 v1.7.0 / v1.22.0 的发布通知**。

### 命令与退出码（本轮）
| 命令 | rc | 位置 |
|---|---|---|
| `python3 -I scratch/freeze_impl.py` | 0 | `impl/`、`impl-sha256.json` |
| xngen ×2（见上） | 0 | `targets/*hvx*` |
| `python3 -I difftest/run_dt.py --run-dir logs/dt-smoke1 …`（修 RNG 流前，发现 pad/exact 用例流不一致，修了） | 1 | 已保留 |
| `… --run-dir logs/dt-smoke2 --seeds 1 --cases 200` | 0 | `logs/dt-smoke2/` |
| `… --run-dir logs/dt-mutants --seeds 1 --cases 200 --targets scratch/mutants`（阴性对照，预期失败） | 1 | `logs/dt-mutants/` |
| `timeout 7000 python3 -I difftest/run_dt.py --run-dir logs/dt-final1 --seeds 1,2,3 --cases 3000` | **0** | `logs/dt-final1/summary.json` |
| `python3 -I scratch/make_ledger.py dt-final1` | 0 | `ledger.json` |

没有残留后台进程（最终运行与所有监视器都已结束）。没有改动仓库其他文件，未 git commit。

---

# 第 1 轮（第一阶段）记录

## 结论（第 1 轮 = 第一阶段）

**未完成（按指示只做第一阶段）：`PLAN.md` 已写完，停下等监督者审阅。没有生成目标代码、没有证明、没有等价性结论。** 第二阶段有两类外部阻塞：规则工具对这两个 x86 源与 HVX 模板的拒绝（`REQUEST-TOOL.md` T1/T2），以及统一库缺 x86/HVX 的部分已初始化窗口加载等合同（`REQUEST-INTRINSIC.md`）。需要监督者裁定的 5 个问题见 `PLAN.md` §9（D1–D5，各有推荐）。

## 交付物（均在 `work/`）

- `PLAN.md`：源与注册（文件:行）、目标思路、HVX 可行性依据、intrinsic 清单、可复用旧包、预计条件、工作量、风险。
- `REQUEST-TOOL.md`：T1 恒等宏 `xnn_pre_store_impl` 被 R31 拒绝；T2 主文件宏别名被当成 `qcpo_*(__m128i*, int)`（x86）、HVX 的 MACRO 拒绝；T3 遮蔽改名预警；T4 信息。含最小复现命令与规则草案。
- `REQUEST-INTRINSIC.md`：按 ISA 一次列全（RVV 2 条 × 3 VLEN；x86 `_mm_extract_epi16` + mixed_full 变体；HVX max/min/vsplat/int8 UVector/memcpy/mixed_full）。
- `PLAN-sha256.txt`：源、头文件、config、模板、规则工具、统一库 SHA256SUMS 的完整 sha256。
- 探针与日志：`probe/hvx_probe.c`、`scratch/`（`diag/`、`dry-*`、`proxy-*`、`switch-probe/`、`lib_audit.py`）、`logs/`。

## 本轮运行的命令与退出码（全部只读或在 work/ 内；不是门禁运行）

| 命令 | rc | 日志 |
|---|---|---|
| `rvv_ptr_lower.py` v1.21.0，`--isa x86`，原版 s8-sse41 | 1（R31 拒绝） | `logs/dry-s8.log` |
| 同上，原版 u8-sse2 | 1（R31 拒绝） | `logs/dry-u8.log` |
| `python3 -I scratch/diag/run_diag.py`（草稿副本去掉恒等宏语句，诊断，不入包） | 0（两个 rc=0，各 120 条改写） | `logs/diag-run.log` |
| 上游 `f32-maxpool-9p-minmax-hvx-u32.c`，`--isa hvx`（代理） | 1（MACRO 拒绝） | `logs/proxy-hvx.log` |
| 上游 `f32-maxpool-9p-minmax-rvv-u2v.c`，`--isa rvv`（代理） | 0（59 条改写） | `logs/proxy-rvv.log` |
| `python3 -I scratch/lib_audit.py` | 0 | `logs/lib_audit.log` |
| `qcp … scratch/switch-probe/sw.c`（带直通的 switch，最小例子；经 `env-exec.sh`，`timeout 300`） | 0（`Successfully finished symbolic execution`） | `logs/switch-probe.log` |
| `zig cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv68+hvx_length128b … probe/hvx_probe.c` + `qemu-hexagon-static -cpu v67` | 0（`checks=231200 bad=0`） | 标准输出，见 `PLAN.md` §2.2 |

## 修改清单

- 规则工具输出：没有进入包的输出（`scratch/` 里的 lowering 结果是诊断）。
- 新增条件：没有写入任何 spec；`PLAN.md` §4 列出预计登记的条件和依据（C-018 沿用并请确认范围、C-031、C-032 扩展到 16/128 字节窗口、`output_pixels != 0 && channels != 0` 为只有 assert 的候选）。
- 新增 shim、新增 intrinsic 合同、新增 Coq 引理：无。
- 对源码、XNNPACK、仓库其他文件：无改动；未 git commit。

## 发现的问题与下一步

1. **工具：** x86 两个源被 R31 拒绝（`vacc = xnn_pre_store_impl(vacc);` 展开成自赋值）；主文件的 `xnn_load_impl` 等 3 个宏别名被 X-C 当成 `int` 参数的向量出参函数；HVX 路径对同类宏拒绝。除第一条外，去掉恒等语句后 x86 没有别的拒绝（只是拒绝层面，不代表 QCP 能过）。草案见 `REQUEST-TOOL.md`。
2. **库：** x86 的 16 字节加载合同要求窗口全部已初始化，而源的尾部读（`XNN_OOB_READS`）和 `padded[16]`（只写前 c 字节）都读到未初始化字节；需要 `mixed_full` 变体。不能用"已初始化"条件替代（缩小输入域）。
3. **QCP：** 带直通的 `switch` 在最小例子里前端和符号执行通过。QCP-006/QCP-007 的风险按源的结构（外层 do-while 内带 Inv 的 for + if；遮蔽的 `i0…i8`、`o`、`c`）预警，尚未验证。
4. **下一步（等监督者裁定 D1–D5 并安排工具与库）：** 先做 RVV（只缺 `vmax_vv_i8m2`、`vmaxu_vv_u8m2`），冻结源与目标、差分测试；HVX 目标用上游模板实例化；x86 与 HVX 单元等工具与库到位后推进。没有预期的原版不等价，但这是读代码得到的假设，没有被差分验证。
5. 本包 `scratch/a.c`、`scratch/b.c`、`scratch/hvxprobe/p.c` 是更早启动留下的文件，我没有使用其结论。

## 其他

- 没有残留后台进程（探针都在前台跑完）。
- 本轮不含 B1 扫描（没有生成 goal 文件）。
- 重试：HVX 探针一次编译运行通过；工具试跑和库核对各一次；Bash 工具因变量展开限制重写过几条命令（改用脚本文件），没有影响结果。
- 时间与 token 由监督者统计。
