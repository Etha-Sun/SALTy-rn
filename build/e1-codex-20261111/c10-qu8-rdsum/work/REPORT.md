# c10 qu8-rdsum：v1.6.7 pin 更新与快速预检

已完整读取 MSG-22-libm-v167.md、E1-COMMON.zh-CN.md 和发布说明 common/LIBM-REPIN-v167.md。按 MSG-22，本轮只更新库 pin，完成快速预检后停止；**没有运行完整门禁或完整搬移门禁**，两者交监督者执行。

## 改动与检查结果

包内仅两个文件变化：proof/paths.py 将库路径切到 v1.6.7；ledger.json 更新库版本、manifest pin、paths.py 索引及本次记录。C、头文件、spec、Coq证明、策略、规则工具、签字补丁及README均逐字不变。完整变化审计在 audit/v167-repin/；包内README保留此前字节，本轮状态以本报告和ledger新pin记录为准。

新库 manifest SHA256：`c4fe67b3b18c9dd139fa4b83552b2c30bbefb4f08fba1877cf38f76aa21a5869`，286项逐文件校验通过。相对 v1.6.6，仅 common/check.py、common/ledger-v165.json 及新增发布说明不同，所有合同、模型及C函数体相同。

- identity/pins：**rc=0**。复用完整门禁原有 identity 检查块，包含冻结源码、工具、外部环境、合同、库全清单、包索引、变体和签字状态。证据：runs/identity-v167-01/status.json。
- 原失败 common-floor 步骤：**rc=0**。命令：`PYTHONDONTWRITEBYTECODE=1 python3 pkg/proof/run_common_copy.py --jobs 32 --run-dir runs/common-floor-v167-01`。发布检查器逐字复制，仅调整私有副本权限；真实libm差分、四个Coq模型、QCP头配置、负控制、原辅助体回归及假设白名单全部通过。证据：runs/common-floor-v167-01/{status.json,published-check.log,run/status.json}。

快速预检聚合记录 audit/v167-repin/status.json 明确 rc=3、partial，两个组件rc均为0，不冒充完整验收。未重跑kernel差分或kernel证明，没有重试。

## 交监督者：完整门禁

从以下正确工作目录执行，使用不存在的新run目录：

```sh
cd /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c10-qu8-rdsum/work
VEKTO_REPO=/srv/home/yuechunsun/tools/lean python3 pkg/proof/check.py --jobs 32 --run-dir runs/full-original-v167-01
```

## 交监督者：只复制 pkg 的完整搬移门禁

仅在上一步实际 rc=0 后执行；下列目标必须不存在，重跑时更换编号：

```sh
set -eu
cd /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c10-qu8-rdsum/work
c10_v167_reloc=/tmp/c10-qu8-rdsum-v167-pkg-only-01
test ! -e "$c10_v167_reloc"
mkdir "$c10_v167_reloc"
cp -a pkg "$c10_v167_reloc/pkg"
cd "$c10_v167_reloc/pkg"
VEKTO_REPO=/srv/home/yuechunsun/tools/lean python3 proof/check.py --jobs 32 --run-dir "$c10_v167_reloc/check"
```

MSG-22 指定两项长运行由监督者执行。本轮截至此处停止，不能宣称 v1.6.7 已有完整/完整搬移 rc=0。

## 保留的证明结论与边界

此前 v1.6.6 冷门禁 runs/full-original-v166-01 实际 rc=3：NEON三个VLEN各525/525、RVV各99/99、公共入口各14/14，typed Final、标准假设、witness及链接全部通过；唯一失败为旧libm pin。这些历史记录未改写，不能冒充 v1.6.7 新完整运行。此前详细结论、复用、新写、重试及成本保存在 REPORT-before-v167.md。

输入域仍为 C-005（0<rows<=2^24）与C-018，输出逐元素u32模2^32相等；范围为QCP平坦地址C-shim部分正确性。A/Bopt原件未改，V-005仍不采用，唯一人工兼容改写仍是已签字的channels自赋值补丁。性能未测；本轮未新增证明或公理，未修改共享库、未提交git。
