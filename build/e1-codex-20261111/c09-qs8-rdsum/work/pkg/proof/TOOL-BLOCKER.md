# floor 工具阻塞已解除（2026-11-13）

正式路径使用固定工具 v1.21.0 的 R53，以及统一库 v1.6.7 的 qcp_floor_u64 合同和已检查 provider。原版 A、Bopt 均未修改；已否决的 A_fixed 不参与验证。

prepare_neon.py 从冻结 A 生成原生 R53、证明前端预处理及 NEON X-C。check_floor.py 检查六个实际调用点，完整 NEON VC_Correct 再覆盖整函数中的调用义务。门禁还从逐字一致的私有副本执行 common/check.py，重验 provider、libm 差分和假设白名单。

v1.6.4 的 fp64 到 int 转换失败、旧提案及旧门禁失败保存在原工作目录的 evidence/before-r53/ 和 scratch/ 中，属于历史证据，不依赖它们运行本包。当前结果只以本次完整 proof/check.py 生成的 status.json 为准。

当前没有申请新合同、公理、源码兼容改写或修复变体。完整验收要求本地与只复制 pkg 的搬迁运行均从空目录返回 rc=0。
