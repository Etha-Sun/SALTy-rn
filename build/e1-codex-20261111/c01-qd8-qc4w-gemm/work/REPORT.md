# MSG-08a：原版 A 与原版 Bopt 在 C-017b 下条件等价，完整验收完成

## 结论

**在 [VEKTO-C-017b] 全程无 NaN 及既有内存/布局前提下，冻结原版 NEON A 与冻结原版 RVV Bopt 数值等价，覆盖 VLEN128/256/512。** 两次从空运行目录开始的完整门禁均 rc0、partial=false、passed=true；第二次只复制 pkg 后执行。

原版无条件不等价仍是主结果之一；仅限制外部输入非NaN的 C-017 也不足够。保留的有限输入反例为：mr=1,nc=1,kc=2,zp=0，a=[127,0]（8字节可读范围），inv_scale=FLT_MAX，scale=bias=0，lo=-1,hi=1；移位后的点积127乘FLT_MAX溢出为Inf，FMA(Inf,0,0)生成NaN，A输出7fc00000，Bopt输出bf800000(-1)。精确字节见 pkg/cex/finite-domain.json，两次完整门禁均在16配置重放。NaN传播差异按用户裁定处理为实现差异，不申报kernel bug。

**kernel修改数为0。** 已撤销的NaN补丁、修复源及旧证明保留于 history/MSG-02y/pkg/，不进入当前pkg，也未用于本轮正文证明。两侧原版及原harness冻结哈希见ledger。没有重排FMA、标量化或删减优化。

## C-017b 与其余前提

- 可计算合同前提为 `NoNanTrace.c017b := c017b_check=true`。检查器枚举全部packed panel的16个lane，检查inv_scale、lo/hi、scale/bias，以及转换、乘法、FMA各阶段非NaN。包含NEON实际计算的padding lane；RVV仅对active lane计算。允许Inf及不产生NaN的溢出，不以“全部输入有限”代替全程无NaN，也不把两侧输出相等写成前提。
- `c017b_clamp`证明该前提下原RVV的max→min等于复用的数学参考clamp。旧名`fixed_clamp`仅指Coq参考函数，没有使用修复后的C。A侧公开合同保持更强的全binary32域，B侧和caller带C-017b。**检查器只用于Coq/合同，不向kernel插入运行时检查或指令。**
- mr=1，nc/kc>0；NR16 packed布局、A的8字节向上取整可读范围、64位地址容量与分离逻辑前提见pkg/spec.c。[VEKTO-C-018]输入输出分离；保留已批准的nc>16⇒cn_stride%4=0，不增加stride>=64，允许stride=0及整float单元的输出重叠，按顺序overlay保留最后写入。
- XNNPACK冻结版本867d5a344790802ee067be62f572c2e2722bf6fb：fully-connected-nc.c:533的check_output_bounds_f32在535/542拒绝NaN、549拒绝lo>hi，qc4w variant在1095注册、helper在1620调用。本证明不需要额外加入lo≤hi。stride来源为同文件2929及convolution-nhwc.c:2784。代码依据及哈希保留于pkg/cex/L1.md、l1-source-hashes.json和spec/output-layout-review.md；不声称XNNPACK自动保证全程无NaN。
- 统一库v1.6.2，规则工具v1.19，均钉住身份；NEON FPCR=0、RVV frm=RNE，-ffp-contract=off、-static。不观察fflags，±0按数值相等。结论限于记录的C/intrinsic合同模型，不另行宣称完整ISA语义证明或完整XNNPACK operator执行。

## 两次完整验收

| 运行 | 状态文件 | rc / partial / passed | 墙钟秒 |
|---|---|---|---:|
| 原目录，空run | [check02](runs/c017b-check02/status.json) | 0 / false / true | 4582.86 |
| 只复制pkg到/tmp，空run | [搬移状态副本](runs/c017b-relocated-status.json) | 0 / false / true | 4015.45 |

实际完整命令行和子命令均在状态文件中。两次启动时run目录为空；复检需换用新空目录。

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir runs/c017b-check02
```

搬移目录为 `/tmp/c01-c017b-relocated-sqhp9k2a/pkg`，在该目录执行：

```sh
python3 proof/check.py --jobs 32 --run-dir /tmp/c01-c017b-relocated-sqhp9k2a/run
```

每次均重新生成并检查：NEON1157/1157、RVV三种VLEN各321/321（合计2120字段）及四个BodyChecked，caller10字段、非空witness、50模型模块、13条StrategyCheck/Coq策略、7份公开合同和49个拒绝变异、396组原版输入×16配置、396组实际输出对Coq参考模型及C-017b条件下原版RVV输出、16配置执行copy函数体、math辅助函数原函数体及15字段、B1和最终Equivalence证书。所有假设均在STANDARD白名单内，未使用addr_of_arrow_field_inv；无战术级timeout，coqc外层1800秒及32GiB限额，jobs32。

两次使用同一份108文件钉住库存及同一ledger，SHA256为 `0df457f36f4cee56681f99758f567d8816c45fd460f49c150198437f87f56736`。搬移没有复制work/impl、历史变体、开发期prepared-goals或旧vo。全部钉住工件运行后再次核对一致；交付仅清理未钉住的Python缓存，没有修改工件或重录expected.json。包运行所需的原版C均在pkg/impl，工具与统一库是ledger指定的共享外部依赖。

## 复用与新增

复用前任整数wrap32折叠、浮点/FMA/布局桥、A侧全域证明、公开spec结构、策略与合同/变异/B1/call-closure门禁，以及确定性直接证明工厂。新增NoNanTrace、MixedLoadBridge与mixed-load策略适配；v1.6.2的通用mixed-cell读取用库内all-defined引理恢复确定值，没有自定义intrinsic合同或新增公理。按原包规模粗估，复用省去约70%的从零建模/框架准备工作，未测量人时。

## 重试与历史

- C-017反例包和报告保存在history/C017/；前任NaN修复证明及报告保存在history/MSG-02y/。本轮开发细节保存在 [REPORT-C017B-PROGRESS.md](REPORT-C017B-PROGRESS.md)。
- 库升级适配中的类型别名、mixed-load With变量、策略类型参数、模块路径、证明变量编号及归一化作用范围问题均已修正；作废策略的开发回放以rc130停止，不计验收。
- 首次完整check01返回rc3：NEON1155/1157，两个目标仅为full→mixed资源转换。使用统一库full_to_mixed_full闭合，生产生成器定向检查两字段及STANDARD通过；该定向运行、预检、emit-only均保持rc3，不冒充全量。
- 修正后check02与搬移运行均从空目录完整重跑，没有拼接不同运行的通过字段，也没有复用开发期已编译字段。

## 需要监督者

无待处理阻塞、无新增条件或修复补丁待批。用户批准的C-017b目标及完整/搬移门禁均已完成，单次完整运行均少于2小时。仅写本work与/tmp，未提交Git。
