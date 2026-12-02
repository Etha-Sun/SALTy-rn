# c28：请求统一库补 RVV m2 向量减法

2026-11-29；当前冻结库 `intrinsics-v1.7.3`。覆盖证据和逐文件 sha256 见 `library-coverage.json`。

## 缺少的 intrinsic

`__riscv_vfsub_vv_f32m2`，规则 lowering 应映射为 `qcp_p_vfsub_vv_f32m2`。

使用位置：冻结 `impl/f32-vcmul.Bopt-rvv.c:51`（流水主循环实部）及 `:79`（排空实部）。源码先计算 `vaccr=var*vbr`、`temp_r=vai*vbi`，再作 `vaccr-temp_r`。

对 VLEN128/256/512 的三份 `rvv_contracts_vlen*.h` 精确检查：均无该声明。库现有 `qcp_p_vfsub_vv_f32m4`（每份约第 884 行），以及 m2 的 **vf** 减法（约第 878 行），不能替代不同 LMUL/不同参数形态的本项。其余五种 Bopt intrinsic 及 A 所需九种 NEON intrinsic 均已找到。

## 建议语义（供统一库维护者审阅，未在本包实现）

沿用现有 m4 vv subtraction 的合同与 `rv_vfsub_vv_list` 模型：对每个活跃 lane，以 RVV binary32 RNE、gradual underflow 的非融合减法计算 `a[j]-b[j]`；遵循现有 RVV canonical NaN 语义，不交换减法操作数。非活跃尾部由任意 T 表示，长度 N-vl。两个输入资源保留，输出为单独 undef 数组；N=VLEN/16，即三种配置分别为 8/16/32 lane，0<=vl<=N。

请维护者统一补对应声明、配置/alias（若工具需要）、覆盖审计和数值/内存语义验证，并发布新的只读库版本与 manifest。不得只在 c28 增加合同或改源码以避开缺项。

MANIFEST-v173.json sha256：`aaec895034abbae96dab3a4edc7fddcbf5a40987087d2ccc7143f0e6cb6bc276`。

SHA256SUMS sha256：`a4239041ac2172c40b6f48813915e94e7c91bb394a49f37ce1b7968032e4bc48`。

本轮在不依赖合同的原版差分后停止；未生成伪完整 pkg，未开始缺合同的 QCP 证明。

## 已解决

MSG-LIB174 发布的 intrinsics-v1.7.4 已补齐本请求；当前没有这项库阻塞。以上为历史请求记录。
