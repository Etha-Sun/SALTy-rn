# c09 qs8-rdsum：MSG-22 / v1.6.7 交接

已完整读取 MSG-22-libm-v167.md、E1-COMMON 及发布库 common/LIBM-REPIN-v167.md。本轮按指令仅更新库 pin，运行快速身份校验和此前失败的 common/floor 步骤，然后停止；**未运行完整门禁或搬迁完整门禁**。整核最终验收仍待监督者执行。

## 改动与身份

统一库从 v1.6.6 更新到 v1.6.7，发布 SHA256SUMS 的 SHA256 为 `c4fe67b3b18c9dd139fa4b83552b2c30bbefb4f08fba1877cf38f76aa21a5869`，与监督者通知一致。ledger 记录了前后 pin、授权消息和原因，更新了受影响的路径/哈希。相关 Python 文件和两份说明只替换库版本引用，没有其他逻辑改动。

kernel C、spec、全部 Coq 证明、补丁和规则工具均与变更前逐字相同，C-005/C-018、原版 A/Bopt 目标及已否决变体的状态不变。未新增公理、前提或修复。

最终 ledger SHA256：`ce7352c4303197405e2df7941495760ea661bf9650656071f1777f544bdfec1c`。变更前 ledger、被修改文件及完整上轮报告保存在 `evidence/before-v167/`；上轮证明、差分、闭包审计及失败记录仍保留，未冒充本轮完整结果。

## 快速预检查结果

命令：`python3 scratch/precheck-v167.py`。证据目录 `scratch/precheck-v167-01/`，耗时约 101.78 秒。

- 包文件、外部依赖、发布清单及清单内全部文件校验通过。
- 变更范围检查通过：仅版本引用替换及 ledger 更新；kernel/spec/证明字节不变。
- `python3 pkg/proof/run_common_copy.py --jobs 32 --run-dir scratch/precheck-v167-01/common-floor` 返回 **rc=0**。发布 common 检查从逐字一致的私有可写副本执行，通过 libm 固定哈希、floor/provider、真实 libm 差分、Coq 比对、变异拒绝、原始辅助体回归及假设白名单审计。

此前的 libm pin 阻塞已解除。汇总预检查状态为 prechecks_passed=true、partial=true、whole_kernel_verified=false，故意返回 rc=3；不能作为完整门禁 rc=0。该状态及完整命令见 status.json。原始 token usage 不可见，记为未知；本轮未重跑整核证明、QEMU kernel 差分或性能测试。

## 交监督者运行：本地完整门禁

按 MSG-22，完整运行超过两小时，由监督者执行。本轮未启动。请从正确工作目录运行；run 目录须不存在或为空：

```sh
cd /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c09-qs8-rdsum/work
python3 pkg/proof/check.py --jobs 32 --run-dir scratch/check-v167-full-supervisor-01 > scratch/check-v167-full-supervisor-01.log 2>&1
```

## 交监督者运行：只复制 pkg 的完整复验

本地完整 rc=0 后执行。仅复制 pkg，不复制 work/impl、scratch 或编译产物；从其他 cwd 运行并指定已配置的工具环境：

```sh
cd /srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c09-qs8-rdsum/work
portable_dir=$(mktemp -d /tmp/c09-v167-final.XXXXXX)
cp -a pkg "$portable_dir/pkg"
cd /tmp
VEKTO_REPO=/srv/home/yuechunsun/tools/lean python3 "$portable_dir/pkg/proof/check.py" --jobs 32 --run-dir "$portable_dir/run" > "$portable_dir/check.log" 2>&1
```

两次完整门禁均 rc=0 后才能登记交付成功。运行期间保持 pkg 字节不变；本轮依 MSG-22 在快速预检查完成后停止。
