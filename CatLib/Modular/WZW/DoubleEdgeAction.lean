/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:25:21 +08:00
-/
module

public import CatLib.Modular.WZW.LongestAction
public import CatLib.HopfAlgebra.Quantum.WeylDoubleEdge

/-! # Longest Weyl operators through lacing number two

The Cartan product bound and the symmetrizer exclude triple bonds when
all symmetrizers are at most two. The rank-two transfer identities then
give the longest action for every family except G₂.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType) (k : ℕ)
local notation "D" => t.quantumDatum k

theorem edge_bound_two (hl : t.lacing ≤ 2) {i j : Fin t.rank} (hij : i ≠ j) :
    (D).A i j * (D).A j i ≤ 2 := by
  have hs := (D).symm i j
  have hd (a : Fin t.rank) : 0 < (D).d a ∧ (D).d a ≤ 2 :=
    ⟨t.d_pos a, (Nat.le_of_dvd t.lacing_pos (t.d_dvd_lacing a)).trans hl⟩
  have hi := hd i
  have hj := hd j
  rcases (D).edge_cases hij (t.edge_bound k hij) with h|h|h|h|h|h <;>
    norm_num [h.1,h.2] at hs ⊢ <;> omega

theorem edgeTransfers_of_lacing_le_two (hl : t.lacing ≤ 2)
    {X : WeightModule (t.quantumDatum k)} (hX : X.HasIntegralWeights) : EdgeTransfers hX :=
  fun _ _ hij => Transfers.of_bound_two hX hij (t.edge_bound_two k hl hij)

/-- All levels of types A, B, C, D, E and F. -/
theorem longestAction_of_lacing_le_two (hl : t.lacing ≤ 2) : t.LongestAction k :=
  t.longestAction_of_edges k (fun _ => t.edgeTransfers_of_lacing_le_two k hl)

theorem longestAction_of_ne_G₂ (h : t ≠ G₂) : t.LongestAction k :=
  t.longestAction_of_lacing_le_two k (by cases t <;> simp_all [lacing])

end CatLib.WZW.DynkinType
