# MSG43：整数游标注解目标与后续重放

监督者已批准仅修注解。`rvv_functional_cursor.py` 复用原生成器，只在四个 outer Inv 中将十处 `nc*(c_r-byte_address)==0` 改为 `nc*((uintptr_t)c_r-byte_address)==0`。原生成器、MSG41的903个pin、原spec、公开合同、输入域、谓词及C可执行token均未改。旧MSG42的UNAPPLIED补丁保留为历史；授权修复由这个独立生成器实现。

三路每路267处裸指针与逻辑Z字节地址相等、160处scalar store元素偏移、144处weight元素偏移均已排查。store(ak_r+j)的j是float元素数；w/w0/w1+8/16/24与打包模型的32/64/96字节组步长一致。D为逻辑Z，不是C指针。只发现上述十处守卫需要修改。

诊断小单元直接使用完整main前件和修复后的outer后件，保留实际C指针类型、全部资源及尾部入口条件；每路四个返回字段分别对应完整目标entail8/22/36/50（MR4/3/2/1）。`diagnostics/msg43-cursor-units`中有精确单元、raw、映射及证明。三路完整小单元接口和STANDARD审计通过；冷重放QCP得到相同raw，未新增转换安全义务。这些是小单元证据，完整新kernel的raw尚不存在，不计任何完整kernel字段。

`gemm-cursor-generation-targets.json`钉住新三路单元、生成器、工具/模型依赖及小单元重放证据。`check_gemm_cursor.py`默认只准备：严格重做R58 lowering并逐字校验单元身份，不运行完整QCP。加`--regenerate --supervisor-long --vlen V`才执行192GiB完整QCP；成功生成也返回3，必须检查qcp_rc=0、attempt_finished、regeneration_executed及新unit/raw SHA。单路预计约9小时，由监督者执行。禁止使用已停止的msg41-supervisor-rvv512-vl-context01。

完整生成返回后的工具顺序如下，均需新空run目录、jobs32；`V`取128/256/512。参数路径由调用者提供，源码不固定工作目录：

1. `import_gemm_cursor_generation.py --generation-run <监督者run> --vlen V --run-dir <导入run> --jobs 32`：验证新目标manifest、终态、真实192GiB argv和unit/raw后，建立`reuse-rvv-gemm/cursor-192`；字段继承计数为0。
2. `prepare_gemm_cursor_support.py --models-dir <已检查models> --run-dir <support> --jobs 32`：按依赖顺序重新编译24个数学/战术模块，每个coqc最多32GiB、300秒。
3. `gemm_cursor_transport.py --models-dir <models> --helpers-dir <support> --run-dir <transport> --execute --jobs 32`：所有原生定义重新分块、逐字重建并作eq_refl绑定，保留原始VC_Correct签名。
4. `reprove_gemm_cursor.py --transport-run <transport> --vlen V --run-dir <fields> --execute --include-cursor-entries --jobs 32`：将旧2509个字段的tactic源重新置于新原生类型上编译，另备四个cursor-entry recipe。512只有256的tactic参考，不继承其结论；未映射旧ID必须保留为待处理项。每个coqc最多32GiB、有有限外层timeout；这套未来新raw路径尚待实际运行。
5. `audit_gemm_cursor_fields.py --source-run <fields> --run-dir <audit> --jobs 32`：按新unit_goal原生类型独立检查所有已编译字段，并检查STANDARD假设白名单；不能仅凭编译计入通过数。

完整raw回来之前不运行上述新原生字段流程，不虚构字段总数，不直接继承旧128/256各2509字段。归档和完整接口、公共wrapper/配对调用链及运行门禁仍需在实际新raw上闭合，GEMM包继续partial/UNSEALED。原始NaN位不等价主结论不变。
