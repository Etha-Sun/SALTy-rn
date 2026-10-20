# VCMUL 的第三轮入口诊断

保留 `integration-wave2/vcmul-memory/v03` 的同一 proof，未改 C、公共规格、
shim 或模型理论；只把既有已安装 Typed 环境路径重新固定。

`prepare.py` 调用原 source guard，2826 个预处理 token 一致。
`entry01` 以 WP32、单目标30秒/1024MiB 新跑12条义务，9条通过，3条未证；
不声称新增净关闭或完整 kernel 通过。实际公式在 `print01.log`，结果在
`review.json`。入口12项不是整核原有38项的替代计数。

三项均是 RVV 循环入口的历史有效输入/输出分配条件。打印目标显示：
NEON 执行后的 allocation 数组与参数地址的 heap 状态需要精确衔接；
证明不能只重复入口前提。下一步应对循环和 tail 的 frame 做实际检查，
再添加出口保持性切口，所有新切口也必须闭合。

更基础的 uintptr 非零偏移与 Typed shift 的对应仍受既有模型表达限制，
详见原 `integration-wave2/vcmul-memory/address-audit/`。本次未添加地址公理，
也未把 solver failure 解释成实际 C 反例。
