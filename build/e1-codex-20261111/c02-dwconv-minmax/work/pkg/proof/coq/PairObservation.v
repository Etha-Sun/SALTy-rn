From Coq Require Import ZArith.
From Dwconv Require Export SourceModel.
Local Open Scope Z_scope.
Definition dw_pair_observed(DA DB:Geometry)(A B:DwOutput):Prop :=
 forall pixel channel,0<=pixel<dw_width DA ->0<=channel<dw_channels DA ->
 dw_cell_related(A(dw_output_at DA pixel+4*channel))(B(dw_output_at DB pixel+4*channel)).
