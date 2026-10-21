# 四层真实 C step 与非递归摘要：有限成本闭包

此目录是实现摘要路线的有限私有原型，未改原公开C/shim/spec。prototype SHA256：`398e2923d5c7073165a72192a5a02086229b813cb9b1503e45bff1e42c06019e`。原21份source与v3逐byte相同；移除新增four block后，旧prototype普通C tokens也相同。透明DagFpBox桥、原NaN域和原IEEE独立义务保留。

`dag_four_native` 含四个真实 `dag_step_native` C调用，每一步都检查返回区间再供下一步；step自身guard在宽度1时stutter。`dag_lo3/hi3/lo4/hi4` 是从已检查单步组合的有限无环定义。`dag_four_pair_equal` 实际执行两次四步函数，再调用有body的congruence helper。私有nonNaN box前件由实际ghost `if(x==x)`调用点证明，NaN分支仍需完整lo/hi后件。

同一快照 `all-four01` **128/128**（9.24秒，预算600/par32），全部ID唯一无重复；global **9/9**（3.781秒）；controls **4/6** gate=true（33.134秒，false/任意两整数相等未证）。原v3全部86个goal IDs仍在本次全scope中，新四层三函数增加42项（native18、congruence8、pair caller16），全部实际通过。所有source/runtime及模型实际3418文件前后hash相同；这些是同一份128项raw，未将不同版本通过数相加。

同一次run的成本比较如下。CVC5时间列是raw中各goal所报time的和，不能当作串行wall time；没有SMT导出的caller由Qed闭合，也不代表没有验证成本。

| 实际函数 | body VC | 保留SMT总bytes | 最大单份bytes | CVC5 reported time之和 |
|---|---:|---:|---:|---:|
| 两步native | 12/12 | 43864 | 21932 | 2.99s |
| 四步native | 18/18 | 57016 | 28508 | 6.57s |
| 两层congruence | 8/8 | 55856 | 18695 | 2.0598s |
| 四层congruence | 8/8 | 56904 | 19219 | 3.1387s |
| 两次两步caller | 16/16 | 无需导出 | 无需导出 | Qed |
| 两次四步caller | 16/16 | 无需导出 | 无需导出 | Qed |

整个128项scope保留33份SMT2，共3131596 bytes，最大431087 bytes。上述大小仅是保留的initial WP query exports，不含临时tactic child queries，也不测峰值AST/RSS。成本表将artifact文件名逐一映射到实际raw goal，unmapped=[]，详见cost-review.json。四层本次没有出现明显膨胀，不能由此推断31层的规模或成本；9.24秒单次wall也不能与v3的10.882秒直接解释为四层更快。

本轮没有生成31层DAG、没有新的ordinary shim变体。31次结果仍只是已检查的独立整数width skeleton，未建立原FP while循环的步数界/提前退出与完整summary连接，也没有最终midpoint和IEEE桥。原kernel净关闭0，不是新增整核准入。代码差异见v3-to-v4.diff，定义无环审查见source-review.json。

在配置好的原环境，以显式外层bwrap绑定本目录可写、/tmp可写、其余/只读后，执行：

```sh
python3 run.py --already-in-bwrap --name unique-all --scope all --budget 600 --par 32
python3 run.py --already-in-bwrap --name unique-globals --scope globals --budget 180 --par 8
python3 run.py --already-in-bwrap --name unique-controls --scope controls --budget 180 --par 8
```

每solver仍30秒/1024MiB；runner拒绝覆盖同名记录、逐项model前后hash、超行政预算杀整个process group。稳定输入和runner pins见freeze.json；原后端跳过的alignment/indirect-call RTE不在已生成检查范围。独立native32-direct模型的资格边界不变，不能冒称原始v6同一share或fresh-clone工具链安装已验证。
