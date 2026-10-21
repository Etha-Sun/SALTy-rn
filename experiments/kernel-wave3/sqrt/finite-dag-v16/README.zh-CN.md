# v16实际C宽度连接（5新post已检查）

2/4/8/16层分别证明width<=ceil(inputwidth/2^n)，31真实16+8+4+2+1链证明width==1。5/5，9.084秒，model3418/source/runner全相同。没有使用独立整数skeleton结论，也没有新pre/普通C/logic变化。完整23个body/调用前提/全局/control尚需同源检查，旧31 lo/hi仍未闭合，不能宣称新31闭包或原while/IEEE证明。
