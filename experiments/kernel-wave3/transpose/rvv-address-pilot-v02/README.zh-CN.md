本版普通C、公开spec/domain、原shim、模型与rvv-address-pilot-v01逐字相同，仍是独立普通C修改版，未证明原版/修改版全域等价，不计原kernel。原C保存在original/，普通修改范围见ordinary-c.diff及v01/review。

v01 actual pointer9仅3/9（68.842秒），其余6含最早outer output初始关系仍超时；none公式确认已无pointer/int项，但shift_uint32抽象地址和局部量化数据上下文仍影响SMT。本版只改proof策略：纯pointer目标先删除局部forall数据假设、再用官方Wp.unfold展开目标和上下文中的shift_uint32，叶子显式CVC5/Z3。删除假设使命题更强；没有新增cut、前置或未经证明公理。

pointer-core使用tip-only、搜索depth64，避免每步自动SMT和默认depth5中止。controls/helpers/实际body仍allsolvers，SMT30秒/1024MiB、总900秒。全部9目标保留，结果不继承。当前只严格prepare（2638tokens）/7源fresh replay+canonical/实际parse通过，与v01仅harness证明注释变化。

入口：python3 experiments/kernel-wave3/transpose/rvv-address-pilot-v02/diagnose.py controls controls01；accepted后pointer-core pointers01。如无实质改善，先收束有限诊断，不开昂贵整body。任何helper/global、RTE/callpre/frame、原NEON仍是独立债务。
