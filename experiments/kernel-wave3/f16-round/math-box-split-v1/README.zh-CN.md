# 透明ADT两叶：把native数据等式与IEEE比较分开

不改原raw v4、kernel/public spec、共享模型或solver profile。ACSL的float `==` 在本前端仍走IEEE `eq_f32`，不能直接表示区分±0的native数据等号。这里定义普通私有逻辑datatype `type fp_box = FpBox(float);`，仅利用构造子相等性暴露底层结构等号，不添加FP、codec或NaN payload公理。

两个验证单元互不包含对方lemma：

- `box-equality.c` 实际检查 nonNaN且sameFloat ⇒ FpBox相等。
- `boxed-decode-injective.c` 实际检查两个u32域word的boxed decode相等且nonNaN ⇒ 原word相等。

控制项独立：正控要求boxed ±0不同、两种NaN编码decode后的box相同；负控false及“NaN box相同 ⇒ 原word相同”必须拒绝。因此ADT不恢复NaN原始sign/payload。

已完成parser：两叶parser01退出0，controls修正后的parser02退出0。parser01的controls把logic unary minus当作real产生类型错误，原失败源保存在该diagnostic内，未覆盖记录。

`diagnostics/why3-shape01/stdout.log` 实际导出显示，构造子相等已被Qed正常消去：第一叶变为 `forall f,f1; !NaN(f) -> P_math_same(f,f1) -> f1=f`，这里末尾是Why3/native结构等号，并非 `eq_f32`。所以最终SMT可能不保留datatype声明，不能伪称仍有declare-datatypes。

实现依据：固定前端 `LogicSemantics.ml:327` 将float逻辑比较映射到Cfloat.feq；`Lang.ml:648` 将ACSL CTOR标记为Logic.Constructor；`libraries/qed/term.ml:1803` 把相同构造子的比较视为S_injection，随后按其字段作结构比较。这是普通datatype语义，非新增FP定律；实际最终SMT仍须审查无自加FP/codec公理。

```sh
python3 experiments/kernel-wave3/f16-round/math-box-split-v1/run.py \
  /tmp/f16-box-split01 host01
```

3scope独立并行，各WP32、goal30秒/1024MiB、scope admin120秒，session输出每scope独立在/tmp。两叶各必须1/1；controls只能有两个指定负控ensures的unknown/timeout，其他前件/RTE/终止与所有正控均需通过。固定3500模型与case前后核hash，最终SMT与raw完整保存。未通过前不记数学闭包，更不记原kernel新关闭VC。

实际host01：结构等号叶1/1（总1.525秒，CVC5内核16ms），boxed decode单射0/1 timeout（62.768秒）；controls5/7，唯一两条指定负控timeout（32.252秒）。全部exit0、errors为空、输入不变。因此已经检查sameFloat/nonNaN到native结构等号的桥，word decode单射仍是缺口，不称完整inverse。

更小的SMT诊断保存在 `diagnostics/int2bv-only01/`、`int2bv-projection01/`、`projection-composition01/`。纯有界Int2BV单射本身两solver各10秒仍timeout；单变量 `bv2nat(int2bv32(a))=a` 在u32域的投影恒等式却被Z3/CVC5分别以2.402秒/0.005秒证明UNSAT。显式引用这个已独立检查的投影叶后，纯Int单射Z3降为0.063秒，FP组合仍timeout；去掉nonNaN约束的NaN反例两solver均SAT。组合诊断明确记录投影依赖及hash，没有将它们塞进原模型或当作WP helper证明。
