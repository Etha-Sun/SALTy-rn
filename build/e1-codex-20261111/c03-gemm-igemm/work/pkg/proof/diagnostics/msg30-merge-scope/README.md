# Repeated merge assertion diagnostic

The four files have identical C tokens. `framed` binds the loop counter to an explicit existential snapshot; `fresh_framed` additionally uses distinct ghost names in the assertion and invariant. The C loop increments an integer cell and decrements a counter, with an initial counter between 1 and 8. These files are diagnostics and never replace either kernel.

All four native QCP generations returned 0. Their exact exported `entail_wit_2_split_goal_1/2` definitions nevertheless require equality between the previous assertion snapshot and a distinct loop-invariant snapshot. For the explicit-snapshot profiles, N=2, old counter=2, old value=0, current value=1, current counter=1 satisfies every pure premise and refutes both conclusions. `Counter.v` proves the negation of each actual generated definition. The eight independent assumption queries are closed under the global context.

The complete real IGEMM 32-column do-loop with distinct assertion ghost names also generated successfully in 901.724 seconds at 64 GiB. Its `do_probe_entail_wit_6_1/2` still maps current register arrays to the previous Merge0V0..3 without fresh existential binders. This connects the small diagnostic to the remaining production binding obligations; it is not a proof that every pending kernel field is false.

From the package root, after building the existing models, reproduce the native diagnostic and independently recheck the eight Coq negations:

```sh
python3 proof/replay_merge_scope.py --jobs 32 --models-dir MODEL_RUN --run-dir EMPTY_RUN --regenerate
```

The diagnostic returns 3 on successful replay, always remains partial, and contributes zero positive kernel fields. It must not override the separate failed native full gate or the open body/caller proofs.
