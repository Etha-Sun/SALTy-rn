# c29 s8-vclamp

原版 A/Bopt 不等价：n=1、x=0、lo=1、hi=0 时输出分别为1和0。条件证明目标采用 C-018、C-019、来自 XNNPACK init 的原始参数 signed-byte 范围，长度不超过 PTRDIFF_MAX；输入提供 n+7 可读字节，两个输出各 n 字节。A/Bopt 未修改，RVV 固定 VLEN128/256/512、SEW8、LMUL8。

仅以新运行目录 status.json 的 passed=true、partial=false、whole_kernel_verified=true 及退出码0判定完整验收。

```sh
python3 proof/check.py --jobs 32 --repo <repository-root> --run-dir <empty-directory>
```

只复制本 pkg 到新位置即可执行同一命令。外部统一库 v1.7.4 和工具环境由 ledger 钉住。开发可加 --stage goals 或 --stage proofs，开发阶段固定返回3。函数正确性依赖统一库 intrinsic 合同及 QCP C 模型；有限差分测试不能替代这些建模前提。
