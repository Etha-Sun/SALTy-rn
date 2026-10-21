# v19：真实31层输出关系的结果接口变体（完整小闭包已冻结）

普通C784 token、DAG定义、原21份kernel/shim/public spec与v18完全一致。pair仍真实执行两次31层并检查a.lo==b.lo && a.hi==b.hi，输入合法域仍same_float及原lo/hi界，未增加公开前提。变化只在proof合同和ghost接口。

旧v18的纯逻辑hi31(x)==hi31(y)辅助定理仍未证明，完整失败259/260保存在v18；这里**替换该私有辅助接口**，不把旧定理说成已证。新有体proof_dag31_result接收真实a/b字段；6条requires是两侧summary/NaN输出形状、same_float、原bounds，必须逐一由实际调用方证明。

实际step及2/4/8/16/31新增NaN=>lo保持合同，配合真实31 width==1证明NaN=>输出(lo,lo+1)。非NaN用已有checked FpBox与未改的lo31/hi31定义。13条width/NaN post **13/13(8.317s)**；新helper体 **10/10(2.32s)**，含3assert/2callpre，均为相同v19快照。

完整新23函数 `all-real-result01` 最终raw **272/272(203.728s)**，272 unique，无重复/未证；全部60条caller pre、其中6条新增result-helper pre均闭合。实际31 native24/24、结果helper10/10、pair输出目标等均在同272scope通过。globals9/9(3.818s)，controls4/6 gate=true(33.413s)，false与任意整数等值保持未证；不拼旧版局部计数。

所有run单goal30s/1024MiB，实际3418 model/source/runner逐hash。原while对应、最终midpoint/RNE、IEEE仍独立未证，未新增整核准入。RTE指WP生成项，既有unsupported aligned/valid_function和模型memcpy边界仍保留。

`freeze.json`锁定源/runner/input，`review.json`含完整raw/新caller前件与调用图。Clang ghost诊断12可达定义全在scope、无间接调用，pair静态62个guarded step；诊断本身不是证明。重跑入口：外层bwrap可写绑定后 `python3 run.py --already-in-bwrap --name NEW_RUN --scope all --budget 600 --par 32`，另跑globals/controls。
