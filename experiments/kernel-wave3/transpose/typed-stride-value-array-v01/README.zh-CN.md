仅旧value保持一条goal的有限diagnostic，v02 C/spec/合同/模型不变。先保留已checked旧forall的lane实例，sound clear无关forall/chunk/framed，再用官方Wp.array分解目标两次store-read，Same/Diff完整4分支逐叶unfold/显式SMT，无新cut/前件/lemma。Wp.array源码TacArray.ml，模式M[W[V]][X]按Pattern.ml解析成Get(Set(M,W,V),X)。

none preview01实际26tactics/4子goal，script确认选择的是word heap store后的两个读取，其他附带invariant仅Qed/none，无SMT。预览不是proof。host命令python3 experiments/kernel-wave3/transpose/typed-stride-value-array-v01/run.py check array01，总180秒/WP32/SMT30秒1024MiB。必须4分支全关，不称整5body或kernel。
