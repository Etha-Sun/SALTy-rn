R58 evidence and scope

The approved tool is rvv_ptr_lower 1.23.2. The package ledger pins its script, config, README and stub headers in `igemm_r58_lowering`. The command explicitly passes `--do-while-normalise`; the legacy default tool remains separately pinned for historical generations and GEMM.

R58 executes each compound body before evaluating its original condition, then breaks when that condition is false. The tool rejects a continue bound to the transformed loop, a condition captured by a top-level body declaration, and unsupported condition/comment forms. The IGEMM lowering records nine R58 edits for its three loops (replace the opener, insert the original condition test, remove the do-loop suffix). No kernel C was edited manually.

The annotation generator places the previous body-entry assertion at the normalized loop head as an invariant, including p>0. The backedge is taken only after the original nonzero-p condition; the break exit carries p=0. The public precondition and postcondition match the frozen corrected02 unit byte for byte. No input-domain condition or intrinsic contract was added.

The four synthetic cases keep their original public contract. Each has six safety, two entailment and one return obligation. `Proof.v` proves these actual generated definitions; the replay driver separately retypes all 36 constants and checks STANDARD assumptions. These are diagnostic positive controls, not kernel fields.
