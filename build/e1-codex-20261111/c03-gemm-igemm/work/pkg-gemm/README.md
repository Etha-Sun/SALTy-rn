MSG-41: the proof-side vl context repair is implemented and pinned. Kernel C,
spec, intrinsic contracts, input domain and output-state definitions are
unchanged. Three small-unit profiles passed 190/190 actual fields each,
complete native interfaces and independent exact-type/STANDARD audits;
their regenerated raw goals are byte-identical. These are 570 scoped fields
and zero full-kernel credits. See [the repair and replay instructions](proof/GEMM-VL-CONTEXT.zh-CN.md).

Full repaired-target QCP generation still requires the supervisor's three
192 GiB commands in REPORT.md. The worker has only prepared their actual
192 GiB argv and has not executed them. Old raw goals, countermodels and
proof counts remain generation-specific; the repaired full target needs
new raw binding and independent proof/audit. This package is UNSEALED and
partial; original NaN-bit inequivalence and C-017b/C-018 remain unchanged.

MSG-40: this GEMM development package is UNSEALED/partial. The NEON private
body remains closed at 883/883 actual fields. Independently native-type and
STANDARD audited RVV fields are 400/2833 (VLEN128), 2490/2833 (VLEN256), and
2478/2833 (VLEN512); the supervisor RVV128 structural first pass is separate
and was still running at this snapshot. All pending pure fields at VLEN256
and VLEN512 have been discharged.

Twelve original generated which_implies fields are formally refuted, with
zero positive credits. See [the checked generation blocker](proof/gemm-generation-blocker/README.zh-CN.md).
The independent audits bind the refutations to the original native fields.
The actual C loop's vl range facts are absent from these universal generated
obligations. Full interface closure requires supervisor review of context
preservation and approved regeneration; MSG-40 prohibits further QCP runs.
No C, spec, input domain or intrinsic contract has been changed. Original
NaN-bit inequivalence and C-017b/C-018 remain unchanged. check_gemm.py keeps
returning rc3 and explicitly reports the refuted generated fields.

Generated GEMM copy bodies passed 22 QEMU configurations and 551392 lane
checks in msg40-gemm-copy01. This is runtime evidence, not formal closure.
The accepted original IGEMM package is separate and unchanged.

The records below are historical and do not override this MSG-40 status.

MSG-35: the actual original NEON IGEMM body now has 642/642 checked fields,
a compiled complete VC_Correct interface, and an independent STANDARD/type
audit. The accepted RVV R58 bodies remain 949/949 at each VLEN, and the ten
public wrapper/comparator/product units have complete interfaces. The
standalone full relocated gate is pending; the combined GEMM result remains
partial. Original counterexamples, C-017b, C-018 and kernel C tokens are
unchanged. See the standalone commands below.

MSG33 supersedes the historical MSG31 generation status below. The supervisor completed all three R58 IGEMM QCP runs (rc0, 949 actual fields per VLEN). Newly proved exports and independently checked STANDARD assumptions are archived in `proof/reuse-rvv-igemm/r58-33/manifest.json`; old corrected02 counts apply only to the old goals. The audited counts are 949/949 (VLEN128), 949/949 (VLEN256), and 949/949 (VLEN512). All three complete native `VC_Correct` implementation modules are included in the source bundle and checked by the replay driver. Closure of the complete C03 kernel pair and callers remains pending.

Replay the new actual proofs from source with `python3 proof/replay_r58_igemm.py --models-dir <checked-models> --legacy-replay-dir <checked-corrected02-replay> --run-dir <empty> --jobs 32`. The driver validates all dependency source hashes, rechecks byte-identical definition closures before allowing an old actual-field import, compiles new proof sources, and independently audits exact types and STANDARD assumptions. A successful partial replay returns rc3. No work-directory source is required. From the copied package, build and audit dependencies, then replay (each successful partial stage returns rc3):

```sh
python3 proof/models.py --run-dir /tmp/c03-models-new --jobs 32
python3 proof/replay_rvv_igemm.py --generation corrected02 --models-dir /tmp/c03-models-new --run-dir /tmp/c03-legacy-new --jobs 32 --coq-seconds 1200 --execute
python3 proof/replay_r58_igemm.py --models-dir /tmp/c03-models-new --legacy-replay-dir /tmp/c03-legacy-new --run-dir /tmp/c03-r58-new --jobs 32
```

For repeated development replays, `--prepare-goals-only` compiles only the six pinned Layouts/goal definition modules; a later `--goals-dir <prepared-goals>` may reuse those definitions after exact source, generation, and dependency-state checks. Every field proof is still compiled from source and independently audited. This option never reuses field proof status.

GEMM has four corresponding tail do loops. Approved R58 lowering and all three annotated units are pinned in `proof/gemm-r58-generation-targets.json`. `proof/diagnostics/msg33/gemm-r58-comparison.json` records the bounded RSS measurements: the unchanged main slice completes; both complete tail slices time out, so no full-run memory improvement is established. Supervisor commands (12 hours, 64 GiB) are in `proof/diagnostics/msg33/gemm-r58-handoff.json`.

Historical MSG31 record:

MSG31 R58: The four-way integer positive control passes all 36 actual fields and independent STANDARD audits. The three full IGEMM attempts timed out after 6900 seconds while printing Coq files (no complete raw goals, no new kernel-field denominator). Legacy corrected02 counts remain generation-specific. See `proof/diagnostics/igemm-r58-native-timeout.json`. R58 units are frozen in `proof/candidates/igemm-r58/` and pinned by `proof/r58-generation-targets.json`.

Replay the positive control with `python3 proof/replay_r58_scope.py --models-dir <models> --run-dir <empty> --jobs 32 --regenerate` (partial rc3). Regenerate lowering with `python3 proof/prepare_igemm_r58_original.py --run-dir <lowering> --jobs 32`, then prepare a VLEN with `python3 proof/prepare_igemm_rvv_units.py --lowering-dir <lowering> --run-dir <unit> --vlen 128 --jobs 32 --do-while-normalise --memory-gib 64 --seconds 43200 --supervisor-long`. Only the supervisor should add `--execute` for this >2h command. Repeat for VLEN 256 and 512. The driver verifies fixed input hashes before QCP. Complete kernel and caller closure remain pending.

# C03 GEMM / IGEMM：C-017b 开发包

目标为原版 A 与原版 Bopt 在 VLEN128/256/512 下条件等价，未修改 kernel。
**整核证明尚未完成。** 此包没有正式成功入口；诊断通过也返回 rc=3，
status.json 明示 partial=true、formal_complete=false、passed=false。

```sh
python3 proof/check.py --jobs 32 --run-dir /absolute/path/to/new-run
```

`proof/Conditions.v` 显式定义 C-017b：活动逻辑输入、权重、bounds 非 NaN，
并要求每个输出从 bias（d=0）开始的每个顺序 FMA 前缀非 NaN。
这允许安全的 Inf 输入及有限输入溢出到 Inf，不能把有限数条件隐含进去。
该模型不约束不可观察的寄存器尾部；若要求物理执行中所有无效 lane 也无 NaN，
那是更强前提，本包没有宣称与该物理条件充要等价。
GEMM 公共合同目标在 `spec.c`；IGEMM 公共声明目标在 `igemm-spec.c`；与实际循环的连接仍待完成。

当前入口检查原版反例重放、C-017b 原版整核差分、v1.21 重新 lowering、
v1.6.6 合同字节身份与变异、公共声明相等与变异，以及数值支持的源码编译和
独立 STANDARD 假设审计；还重编译当前模型与两组策略，执行生成 copy helper 原函数体。差分包含独立 oracle 的每个 FMA 前缀检查；
有限样本和支持引理不构成实际 C 函数体证明。

`proof/ZeroSkip.v` 证明 +0 乘积不生成 NaN 时，跳过单次 FMA 保持既定观察关系。
`RepairBridge`、`fixed_clamp` 等旧名字只表示复用的纯 Coq 数学函数：
`Conditions.v` 证明它在 C-017b 下等于原版 RVV clamp。没有使用修复后的 C。

固定统一库 v1.6.6 和规则工具 v1.21 全部随包保存；ledger 使用包内相对路径。
固定编译器、QEMU、QCP/Coq 运行环境由 `environment.json` 定位并由 ledger 钉住。
`RVV_PTR_LOWER_REPO` 只指向外部工具链环境，包外 work 文件不是运行依赖。

历史 NaN 修复包已撤回，不在本包。两份 `k=k;` QCP兼容补丁已由用户在
2026-11-12 签字（P-QCP006-batch1）；监督者 MSG-09a 确认签字针对补丁本身、对当时 v1.19 新base
继续有效。本轮 v1.21 迁移保持补丁字节及函数C tokens不变，沿用既有签字。补丁、签字通知及新base/结果SHA由ledger登记，prepare_original.py
每次从原版重新lower后fuzz=0应用并核对身份；冻结原版不变。

当前门禁仍未建立实际body合同相等、完整kernel B1和最终equivalent/caller。
已有A侧849个内部VC及公开caller的955个证明支持模块已用当前依赖重新编译；
当前目标与旧证明的连接逐字段由Coq检查，清单中的current_fields与current_pending分别记录已检查和待证字段，不能直接继承旧通过状态。proof/prepare_neon_units.py只增加注释和已签字兼容补丁，
新生成目标与实际Coq证明均需重新检查。

IGEMM A 的新功能注释候选在 proof/templates/igemm-neon-functional.c；
prepare_neon_units.py --kernel igemm --functional 选择它。它保留原版C tokens，
用 packed_heap 表示活动前缀与未初始化padding，累加器绑定到flattened FMA递推，
5处真实输出写入通过out_state/out_frame保留值。候选的全部实际VC和公共caller仍待证明。
supervisor_long.py 的 neon-igemm-functional 目标可重建此候选；默认仅准备，
--execute 才执行。内存阶段旧目标仍可诊断，但不是功能目标的替代品。

历史 MSG-17a 使用规则工具 v1.21.0、统一库 v1.6.5；MSG-20 已迁移到 v1.6.6。四份原版及已签字补丁后的
C tokens 与旧 lowering 一致，历史版本已移出当前包并保留在工作区归档。
IGEMM 功能注释候选在内层 for 后的 if 前增加 `emp which implies emp`；
AnnotationIdentity.v 和实际生成的小例子 VC 均已检查，独立假设查询为 Closed。
这条注释不改 kernel C 或 Require/Ensure。它已绕过已知 QCP-006 小复现，
MSG-17a 的1700秒探测当时未完成；MSG-20 的两份 A 侧完整功能目标现已生成，
字段证明状态以 proof/reuse-neon/manifest.json 和 proof/reuse-igemm/manifest.json 为准，仍不能登记整核已证。

MSG-20：统一库已迁移到v1.6.6。入口局部游标注释显式携带Require已有的0<N，
输入映射切点携带已有的引用列表长度，mixed-load关系转换切点保留返回的前缀/后缀资源。
这些均为证明注释；冻结C、公共Require/Ensure及两份签字补丁不变。

proof/reuse-igemm/封存历史部分证明和当前实际字段证明，manifest明确roots为空、formal_complete=false。
两个bundle均保存当前完整raw goal与对应unit；current_generation记录其SHA及全字段数，current_fields只登记已通过Coq的字段。
check.py会从源码重新编译，并执行独立STANDARD查询；不能用这些字段代替新生成、公共caller或Bopt整核闭包。
Bopt IGEMM的生成器为proof/prepare_igemm_rvv_units.py，支持三个VLEN并检查全部普通C tokens不变。
它尚未完成完整目标生成或证明。完整长跑可通过包内入口准备：

```sh
python3 proof/supervisor_long.py --jobs 32 --target rvv-igemm-128 --run-dir /absolute/path/to/new-run --seconds 21600 --memory-gib 128
```

默认只准备，不运行QCP；超过2小时的执行由监督者加入--execute后运行。
替换target中的128为256或512可准备另两个固定profile。生成成功也不等于Coq证明完成。

MSG-23: RVV GEMM scalar borrowing now preserves the C address form. A direct
`*akN` read owns `store(akN,...)`; an indexed `akN[j]` read owns
`store(akN+j,...)`. This avoids QCP's raw-pointer versus zero-offset lookup
mismatch. The generated annotations change 40 store-address occurrences
around 20 direct reads; the 80 indexed reads retain their original form.
Ordinary C tokens, public and intrinsic contracts, and the input domain are unchanged.
The controlled original four-row scalar-statement probe generated with QCP rc=0;
all 13 of its VC fields and its complete VC instance compiled, with an independent
STANDARD audit. This local result does not establish the full loop or kernel.
The three updated RVV GEMM unit hashes are pinned in generation-targets.json.
RVV IGEMM's three targets are unchanged and have passed package preparation again.


MSG-24 output annotation update: GEMM and IGEMM store-closing annotations now
match an existential destination D, with D minus the canonical destination equal
to zero as an explicit proof obligation. This preserves actual store addresses, including
integer-cast terms, without changing any intrinsic contract or C token. GEMM also
retains vl until its original block exits and uses logically equivalent
zero-product guards in the tail cursor invariant to avoid frontend disjunction
expansion. Full generation and Coq closure are still pending. Work-directory
probes and generic bridge lemmas are diagnostic evidence, not packaged full-kernel
proofs; the previously proved A-side field totals remain unchanged.


MSG-25 scalar annotation update: IGEMM direct `*a0` reads now borrow
`store(a0, ...)`, while subscript reads keep `store(a0+i, ...)`. Only six
annotation addresses per VLEN changed. All C tokens, entry and intrinsic
contracts, loop invariants, and GEMM generation targets are unchanged.
Bounded scalar controls and complete original remainder-loop probes are
recorded in the work directory. Full IGEMM generation and Coq/caller closure
remain pending; these probes do not constitute a full-kernel proof.


MSG-26 IGEMM annotation update: each original entry do-loop now starts with
an Assert containing its complete original loop invariant and the known p>0
guard. The three cuts reset inherited symbolic history; all other generated
unit bytes, C tokens, contracts and original invariants are unchanged. The
complete 32-column entry-loop diagnostic covers both zero/nonzero branches
and the depth loops. It is generation evidence; whole-kernel Coq/caller
closure remains pending. GEMM production targets and supervisor runs are
unchanged; its separate merge experiment remains in the work directory.

MSG-27 corrects only IGEMM RVV proof annotations: load groups use Coq Z.sub on byte addresses, inner invariants retain the known column-branch bounds, output progress retains nonnegative vl, and the four-scalar view retains its window length. The unchanged four-scalar C read fragment has an 11-field complete checked instance and an independent STANDARD audit. Whole-kernel generation, Coq closure, and callers remain separate pending gates. New QCP executions use a 64 GiB limit.


MSG-29b adds eight GEMM unroll-body merge assertions per VLEN. Each reuses
the full existing value/heap invariant and the known loop guard. All 24 loop
invariants also retain the exact bits of the original clamp-bound loads.
No ordinary C tokens or public input/output contracts change. The lexical
live-object inventory and complete local entry adapters cover all eight
shapes at each VLEN. These local results do not establish a production body
or caller theorem.

The source-only bundles `proof/reuse-rvv-igemm/raw26` and
`proof/reuse-rvv-gemm/merge29b` have independent bounded replay and STANDARD
audit runners. The former archives 529/891, 528/891, and 528/891 fields of
the original MSG26 full goals; it is historical evidence for those exact
formulas. The latter checks local merge-entry adapters and original bound
loads, plus the checked added Assert of the complete 213-field case 3 slice.
The other 212 slice fields remain pending. Counts from either bundle must not be used as a complete proof of
the revised production generation. `proof/check.py` includes these partial
components after its existing native and support checks, and retains rc=3
when all diagnostics pass. Whole-kernel closure remains pending.

All newly modified QCP runners enforce 64 GiB. Each coqc retains an outer
finite timeout and a 32 GiB process limit, with 32 configured workers.

The `proof/reuse-rvv-igemm/corrected02` bundle pins the three fresh complete
revised goals and independently checks 852/891, 853/891, and 853/891 actual
fields. Its proof sources are recompiled against the revised formulas; old
raw26 proof verdicts are not reused. The remaining fields and all complete
production body/caller instances are explicitly pending. `proof/check.py`
replays and audits this bundle separately from the historical generation.

A fresh relocation found six existing A-side IGEMM proof scripts exceeding
the outer 240-second limit in generic register-address rewriting. Those six
scripts now import the checked address equality in
`proof/reuse-igemm/coq/C03Msg29bNeonAddress/AddressEq.v` and use ordinary
field-address rewriting. All six unchanged statements and the helper have
passed independent STANDARD checks; the A-side proved-field counts do not
increase. No native code, input domain, or intrinsic contract changes.

Native QEMU components run separately from Coq pools in the full gate. A
fresh concurrent run reached the unchanged 90-second native limits, while
exact controlled replays of the same binaries and inputs passed in 7.6-8.5
seconds at the same limit. The gate keeps all cases, compiler settings,
comparisons, timeouts, and jobs=32; it adds no retry or skipped check. Failed
relocation runs remain separate evidence.

MSG-30 extends the corrected02 bundle to 2597 checked source modules. The
remaining production body/caller obligations stay open.
`proof/diagnostics/msg30-merge-scope/` contains four integer diagnostics with
identical C tokens and eight Coq-checked negations of their actual generated
pure split definitions. `proof/replay_merge_scope.py --jobs 32 --models-dir
MODEL_RUN --run-dir EMPTY_RUN --regenerate` reproduces the pinned native
queries and independent assumption checks. This diagnostic contributes zero
positive kernel fields. The native full-gate failure remains unresolved.

MSG-35 adds a standalone IGEMM call-chain bundle in `proof/igemm-pair/`.
It contains the exact private-to-public wrappers for all three VLENs, the
C/NaN comparator, the product caller, and checked output-postcondition and
nonempty-domain witnesses. Literal contract identities have mutation
controls. `native.py` regenerates all ten public units and byte-compares
their raw goals; `replay.py` rebuilds every module and independently audits
actual field types and STANDARD assumptions. These scoped tools return 3
and do not certify missing private bodies.

`proof/check_igemm.py --jobs 32 --run-dir EMPTY` performs a partial preflight
and returns 3. The full standalone gate additionally requires `--execute`: it repeats strict
lowering and checks identical prepared kernel units before reusing the
completed native generations, rebuilds every Coq dependency closure, checks
the complete VC interfaces and contract chain, and reruns original
counterexamples and all helper bodies. Optional `--regenerate-kernels
--supervisor-long` also repeats native kernel generation; each RVV profile
previously took about 9550 seconds at 64 GiB and must be run by the supervisor.
Only a successful full replay returns 0. The combined GEMM/IGEMM `proof/check.py` remains partial while GEMM is open.

`difftest/igemm_helpers.py` runs original kernels through the exact public
wrappers, pointer helper and comparator on the separate ISA QEMU workers.
`difftest/igemm_pair_replay.py` executes the exact product-caller and
comparator bodies on the host using ABI proxies for the freshly checked
worker outputs. It records this boundary explicitly. The frozen original
counterexample corpus is unchanged; `difftest/igemm_original.py` compares
its IGEMM projection without recording or replacing expected outputs.
