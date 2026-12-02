# MSG-08b 已批准的直接向量修复

批准依据：evidence/FIX-APPROVAL.md末尾“修订”。两个奇数NC权重尾部直接调用stride=8的 `__riscv_vsse32_v_u32m2`；NULL bias header用vl2写两个零。2个逻辑改动点，C +3/−9；保留全部向量循环、NC4/NC2调度和完整通道段存储，不使用用户helper。

补丁Bopt_fixed-padding.patch对冻结Bopt零fuzz、无offset重放得到同目录源文件。规则工具v1.19.0已接受，58处rewrites、0拒绝；proof/lowered-fixed/现为本变体的新产物。native三方及各自lowered体的40配置×2520例完整状态差分通过；直接原件另有20配置×3276例覆盖到kc=65。

旧标量版本在work/history/pre-msg07a-pkg/；旧helper版本在work/history/pre-msg08b-pkg/。二者均不用于本变体证明或测试。新变体QCP仍等待vsse32统一合同v1.6.3；门禁保持repair_transition和非零partial状态。硬件性能未测。
