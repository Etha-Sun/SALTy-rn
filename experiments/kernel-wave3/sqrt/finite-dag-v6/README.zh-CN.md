# 八层有限成本记录 v6（未全闭合）

同快照all 163/164（38.931秒），globals9/9、controls4/6gate=true，source/runtime与3418实际模型文件前后相同。原source21字节与前版相同，无原kernel/shim/spec更改；新ordinary C只属于本目录私有prototype。NaN域保留。

本版实际执行两次已checked四步函数，lo8/hi8定义为有限4+4组合。只有native hi8后件未过。exact sequent只有既有lo4/hi4整数等式以及目标hi8定义关系；只读actual符号接口确认L_dag_hi8 arity3，见diagnostics/eight-hi-symbols01。v7只尝试checked unfold该实际符号，不扩大层数或削弱前提。

精确pending、每函数成本和retained SMT导出大小见review/cost-review；保留导出不等于临时tactic child流量或峰值AST/RSS。freeze固定失败输入，不能把不同版本局部通过数相加。未展开31，未证明原FP loop/最终midpoint/IEEE对应，原kernel净关闭0。
