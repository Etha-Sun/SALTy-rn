# c26 f32-vmin：原版不等价，另证无 NaN 条件版

原版 A≢Bopt 已在新服务器 QEMU 复现。未修改任何 kernel。C-017/C-018 下，VLEN 128、256、512 的条件版已在全新完整门禁 full-02 中通过；最终包的搬移复跑 relocated-01 也已完整通过。

## 主结果与条件

最小反例：n=1、batch=4，a=0x7fc12345、b=0x3f800000。原始 NEON 输出 0x7fc12345，最终优化 RVV 在三个 VLEN 均输出 0x3f800000；交换输入也复现。每个 profile 测试135案，其中45案单侧 NaN 不等价。完整原始命令与位模式见 runs/full-02/originals/status.json 及各 .out。NaN 对有限值的差异不被公开观察关系接受，始终作为主结果。

L1：XNNPACK binary-elementwise-nd.c:91–96 选择 minimum config；binary-elementwise-config.c:825、836 选择 NEON kernel；binary-elementwise-nd.c:500–534 的 setup 只保存指针，不能据此证明 NaN 不可达。详细分析见 pkg/difftest/REACHABILITY.zh-CN.md。

条件版采用本批第6节已批准的 C-017（历史 C-002：输入无 NaN），以及 C-018（输入、输出缓冲区两两分离，不覆盖原地/重叠调用）。这不是声称调用方强制保证无 NaN。两输入各有 n+3 个可读 float，输出各有 n 个可写 float；padding 条件来自 A 的四元素尾部读取代码分析。保留 Inf、subnormal、±0；未引入其他数值域条件或修复变体。

条件版在原源码上证明两侧 fp32 输出列表完全相同，再导出“数值相等或双方 NaN”的观察关系。RVV 固定 SEW32、LMUL4，分别实例化 VLEN128/256/512；vf 为全称参数，满足库的三段 vsetvl 关系，没有固定成 min。NEON FPCR.RMode=RN、FZ=DN=AH=0；RVV frm=RNE、vstart=0；编译使用 -ffp-contract=off、-fno-fast-math。

## 验收与交付

- 包：pkg/；唯一完整入口：pkg/proof/check.py。
- 首次全新完整命令：`python3 pkg/proof/check.py --jobs 32 --run-dir runs/full-02`，rc=0、partial=false、whole_kernel_verified=true，510.98秒。
- 最终包搬移路径与命令：relocation.json、logs/relocated-command.json；运行目录 runs/relocated-01，rc=0、partial=false、whole_kernel_verified=true，516.67秒。复制品已封存于 relocation/pkg；所有钉住文件与交付 pkg 逐字节相同。
- 全部函数体 VC_Correct、公开 equivalent/比较器、B1 扫描、假设白名单、非空见证、原版反例、原版/规则产物差分、实际 copy 体和比较器执行、intrinsic fresh 差分、合同逐字比较及变异检查均纳入门禁。
- A/Bopt/harness 的 Git blob 分别为 7665f44d655cf56248320513b5f10da6e9482226、dbdd236f60e8d51a81fa789ade64c92ba3a30cdb、33a1dccc8e73181506768bf8d21657f6de3f02c5；独立核对与 E1 pairing 一致，见 source-origin.json。
- 统一库 v1.7.3 全部 SHA256SUMS 校验通过；MANIFEST-v173、实际头文件、QCP/Coq/Zig/QEMU 与完整规则工具副本均钉住。包内无工作目录绝对路径；生成物和日志放 run 目录。

这是明确 intrinsic 合同和 QCP C 内存模型下的模块化部分正确性。未证明编译器/真实 ISA 对模型的精化、FP flags/traps 或完整终止性，不扩称任意 VLEN。性能未重测，QEMU 时间不作性能证据。完成状态读取对应 run/status.json，ledger 是输入身份记录。

## 复用与新工作

旧 f32-vmin 仅参考 spec/数学，不沿用旧 intrinsic 合同、旧修复版或历史完成结论。c14 复用门禁、比较器和 intrinsic checker；同批 c25 的浮点排序/minmax桥、NEON 内存/尾部证明复制成独立 min 版本并重新编译。主要新工作是 Bopt 双块流水不变量、active lane/输出前缀连接、三个 VLEN 实例及可搬移门禁。

复用省去了从零建立浮点排序桥、NEON 尾部和差分工具的主要工作；没有做受控成本比较，不能给出精确节省比例。时间/token 由监督者事件流统计，token 本地不可见。

## 重试与需监督者事项

开发记录保留 REPORT.development.md、logs/、runs/。主要重试：接入数组策略；修正 Coq String/list scope；区分 C rem 与 Z mod；补指针算术/full→undef及尾部位判断引理；修正 native harness 的 qcp_assert 接线。未改 C kernel，未新增公理。AllRvv 合并单文件的180秒外层编译返回124，未计作通过；最终按义务选定证明，每个 coqc 使用900秒外层限制，不含战术 timeout。full-01 在证明前因 ledger 缺少工具哈希字段返回3，修正后 full-02 完整通过。

full-02 后仅完善记录门禁（成功差分标非 partial、核对实际编译选项、显式 caller/comparator 调用闭包、ledger 快照）并移出未使用开发脚本；证明、spec、kernel、库和 lowering 工具未变。最终搬移复跑验证的是这些最终文件。

当前无缺 intrinsic、工具新规则、待批准补丁或新条件需要裁定。请监督者按最终运行记录独立复检后登记条件结果；原版不等价仍为主结果。

## 最终封存

`runs/relocated-01/status.json` 为最终门禁记录，rc=0、partial=false、--jobs 32。证据索引为 VERIFICATION.json；run/ledger.snapshot.json 与交付 ledger 哈希一致。搬移复跑重新编译全部依赖、函数体义务及调用链，重新执行原版/产物/模型差分；没有从旧服务器或首次运行复制 .vo。所有完整命令及有限资源预算保留在对应 status.json。

成功差分自身的 partial=false、实际编译选项7条命令检查、四个函数的显式调用闭包、逐字符合同变异检查均通过。最终交付为 pkg/ 与本 REPORT；未提交 git、未修改 A/Bopt，无需新条件或补丁审批。
