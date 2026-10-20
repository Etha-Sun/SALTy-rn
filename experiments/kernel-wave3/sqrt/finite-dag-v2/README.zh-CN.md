# 非递归有限DAG有界试验（部分）

此目录复制原v25单位作为只读输入，额外prototype.c是独立测试程序。未修改原
C/spec，未采用递归logic定义、未解释SqrtImpl合同或未证unfoldbound。

同一prototype快照实际检查all **78/79**（62.804秒）、globals **9/9**（4.381秒），
每次3418模型文件及输入前后同hash。唯一pending是两层summary的hi同值引理。
因此后续双执行caller即使显示绿色，仍不能声称其依赖闭包已完成。v1是54/56，
v2以checked整数half-width helper关闭原单步width义务；单层congruence lemma也
单独checked，但尚未使两层hi后件闭合，不继续盲目展开31层。

已检验的是：真实guarded单步C（原bits_float→double平方比较片段）的lo/hi
summary、区间宽度上界及width1时stutter；真实两次调用到两层非递归summary；
以及显式32项常量capacity表支持的31次整数ceil-halving循环。所有相关body、
callpre、RTE、frame、loop variant都在all scope中，源码范围和raw见review.json。

31次整数循环还未形式化连接至原f32_sqrt的while循环/最终midpoint分支，原
完整IEEE/RNE义务保留。完整31层FP summary未执行。原source目录hash固定于
input-lock.json。受限环境用外层bwrap调用 `python3 run.py --already-in-bwrap
--name NEW --scope all --budget 300 --par 32`；globals/controls另选scope。
