# 八层有限成本记录 v5（未全闭合）

同快照all 180/182（40.657秒），globals9/9、controls4/6gate=true，source/runtime与3418实际模型文件前后相同。原source21字节与前版相同，无原kernel/shim/spec更改；新ordinary C只属于本目录私有prototype。NaN域保留。

本版执行8个flat真实step调用，定义lo5..lo8/hi5..hi8逐层组合。两个native lo8/hi8后件未过；8层congruence和双执行caller虽已过，仍依赖未闭合的native摘要合同，不能称完整小链。后续v6使用明确的新分层4+4私有C变体和balanced8定义，不冒称本版线性8后件已证明。

精确pending、每函数成本和retained SMT导出大小见review/cost-review；保留导出不等于临时tactic child流量或峰值AST/RSS。freeze固定失败输入，不能把不同版本局部通过数相加。未展开31，未证明原FP loop/最终midpoint/IEEE对应，原kernel净关闭0。
