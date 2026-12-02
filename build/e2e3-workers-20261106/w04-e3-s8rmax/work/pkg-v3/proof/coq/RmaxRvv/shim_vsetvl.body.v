Lemma proof_of___riscv_vsetvl_e8m8_safety_wit_1 : __riscv_vsetvl_e8m8_safety_wit_1.
Proof. unfold __riscv_vsetvl_e8m8_safety_wit_1; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of___riscv_vsetvl_e8m8_safety_wit_2 : __riscv_vsetvl_e8m8_safety_wit_2.
Proof. unfold __riscv_vsetvl_e8m8_safety_wit_2; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of___riscv_vsetvl_e8m8_return_wit_1 : __riscv_vsetvl_e8m8_return_wit_1.
Proof.
  unfold __riscv_vsetvl_e8m8_return_wit_1; left; intros; entailer!.
  - unfold vsetvl_rel; lia.
Qed.
Lemma proof_of___riscv_vsetvl_e8m8_return_wit_2 : __riscv_vsetvl_e8m8_return_wit_2.
Proof.
  unfold __riscv_vsetvl_e8m8_return_wit_2; left; intros; entailer!.
  - unfold vsetvl_rel; lia.
Qed.
