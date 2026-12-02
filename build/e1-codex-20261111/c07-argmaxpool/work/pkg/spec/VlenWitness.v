From Coq Require Import ZArith List Lia.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv Witness HeapWitness MemoryConstruction.
Local Open Scope Z_scope.
Theorem contract_pre_nonempty_vlen : forall N,0<N->exists E vf st,
 pool_valid E /\vsl_ok N vf /\pool_heap E (env_O E) (env_I E) st.
Proof.
 intros N HN. exists example_env,(fun a=>Z.min a N),(stt M0 40 96).
 split;[exact example_env_valid| ]. split;[apply min_vsl_valid;assumption|exact example_heap].
Qed.
