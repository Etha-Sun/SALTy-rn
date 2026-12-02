"""hand proofs of the spec unit, keyed by the VC name without the `equivalent_` prefix (the other obligations are closed by the generic tactic)"""
HAND = {}

HAND['return_wit_1'] = """
  unfold @NAME@. right. intros.
  unfold outputs_related.
  entailer!.
"""
