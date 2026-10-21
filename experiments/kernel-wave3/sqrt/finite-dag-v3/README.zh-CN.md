# 非递归两层 DAG v3：实际 C body 小链闭合

本目录只验证共享 scalar sqrt 实现摘要路线的有限小原型，不是原 f32_sqrt 或整个 kernel 的证明。原 IEEE 后件继续保留。prototype SHA256：`eb543205aa1f35ab2c501bd51cb0cfac8b2c519108c859b42ad84967d82b5c7c`。

同一 v3 快照实际 all **86/86**（10.882秒）、global **9/9**（5.988秒）、正反控制 **4/6**（34.6秒，false和任意两整数相等未证）。86个目标ID唯一，无重复。v2原来的hi-congruence待证现在已过；旧单assigns因新增checked call拆成normal/exit两个目标也均通过。所有source/runtime和模型实际3418文件前后hash均相同，21份原source与v2逐byte一致，prototype ordinary raw-C tokens与v2相同。

新增透明私有logic datatype DagFpBox和空body box helper，私有nonNaN前件在真实ghost C条件 if(x==x) 的调用点实际检查；same_float仍允许NaN，NaN分支保留全部原lo/hi后件。完整小叶scope10/10（4.401秒）包括box body、两层congruence body和两个真实调用前提。采用的是已独立检查的nonNaN FpBox结构相等方法，不采用仍未证明的decode injectivity。无新FP/codec定律、无axiom/assume、无递归logic。

all86覆盖实际一步C执行、两个实际调用的二层摘要、两次实际C执行的输出相等caller、整数半宽helper、31次整数width skeleton及其variant、相关bits_float body和新旧helper/callpre/frame/RTE。31次width skeleton不是原FP循环的31步摘要连接；本轮没有生成31层DAG，也没有完成原loop、提前退出stutter到完整summary、最终midpoint分支或完整IEEE的连接。原kernel净关闭数为0，这只是私有成本试验。

稳定原型、runner、source/model hashes见freeze.json。以显式外层bwrap绑定本目录可写（其余/只读、/tmp可写）后，在本目录运行：

```sh
python3 run.py --already-in-bwrap --name unique-all --scope all --budget 300 --par 24
python3 run.py --already-in-bwrap --name unique-globals --scope globals --budget 180 --par 8
python3 run.py --already-in-bwrap --name unique-controls --scope controls --budget 180 --par 8
```

每solver仍30秒/1024MiB；runner不覆盖同名run、前后逐项modelhash、超预算终止整个进程组。普通C/spec/source守卫边界和root使用的独立native32-direct模型资格仍适用。所有新结果按同快照记录，不把v2的78项和新叶相加当作完整通过。
