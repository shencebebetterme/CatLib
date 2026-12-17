/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Basic
public import CatLib.Models.RankFour.Presentations
public import Mathlib.Tactic.DeriveFintype

/-! # The fifteen rank-four models

The parameter tuples come from the model tensors archived with hexagon:2611.00645v1
in `supplements/rank4/sphericality/supplementary/models/tensors.json` at revision
`edc79bd0a828aa5564f6e7a5392bc9be9bb43d48` of
`sebastienpalcoux/grothendieck-ring-classification`.
-/

@[expose] public section

namespace CatLib.RankFour

set_option backward.isDefEq.respectTransparency false in
/-- The rows of the paper's table of unitary models, in source order. -/
inductive Model
  | kleinFour | fibonacciTimesC2 | repD10 | adjointSU2Level6 | fibonacciSquared
  | adjointSU2Level7 | cyclicFour | tambaraYamagamiC3 | evenPartSPrime
  | evenPart2D2 | haagerupH1 | repA4 | adjointE8 | nearGroupC3Three | nearGroupC3Six
  deriving DecidableEq, Fintype

namespace Model

/-- Ordinary multiplicities in the basis used in the paper's supplement. -/
def table : Model → FusionTable 4
  | .kleinFour         => selfDualTable 0 0 0 0 1 0 0 0 0 0
  | .fibonacciTimesC2  => selfDualTable 0 0 0 0 1 0 0 1 0 1
  | .repD10            => selfDualTable 0 0 0 1 0 1 0 1 1 0
  | .adjointSU2Level6  => selfDualTable 0 0 0 0 1 0 1 1 1 1
  | .fibonacciSquared  => selfDualTable 1 0 0 0 1 1 1 0 1 1
  | .adjointSU2Level7  => selfDualTable 0 0 1 1 1 0 1 1 1 1
  | .cyclicFour        => dualPairTable 0 0 0 1 0 0
  | .tambaraYamagamiC3 => dualPairTable 0 1 0 0 0 1
  | .evenPartSPrime    => dualPairTable 0 0 0 1 1 1
  | .evenPart2D2       => selfDualTable 0 0 0 0 1 0 2 2 2 2
  | .haagerupH1        => selfDualTable 0 0 1 1 1 1 1 1 2 2
  | .repA4             => dualPairTable 2 1 0 0 0 1
  | .adjointE8         => selfDualTable 1 0 0 1 1 0 3 2 1 1
  | .nearGroupC3Three  => dualPairTable 3 1 0 0 0 1
  | .nearGroupC3Six    => dualPairTable 6 1 0 0 0 1

/-- Duality swaps the last two labels in the six models containing a dual pair. -/
def dual : Model → Fin 4 → Fin 4
  | .cyclicFour | .tambaraYamagamiC3 | .evenPartSPrime | .repA4
  | .nearGroupC3Three | .nearGroupC3Six => ![0,1,3,2]
  | _ => id

theorem card : Fintype.card Model = 15 := by decide

theorem nonSelfDual_count :
    (Finset.univ.filter fun m : Model => ∃ i, m.dual i ≠ i).card = 6 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- All fifteen tensors satisfy the fusion-table laws, including associativity. -/
theorem table_laws (m : Model) : m.table.Laws 0 m.dual := by
  cases m <;> decide +kernel

set_option maxRecDepth 20000 in
/-- The largest coefficient is six, attained only by the near-group ring of parameter six. -/
theorem multiplicity_bound (m : Model) :
    m.table.multiplicity ≤ 6 ∧ (m.table.multiplicity = 6 ↔ m = .nearGroupC3Six) := by
  cases m <;> decide +kernel

/-- The first entry is the squared norm of the multiplication tensor. The second
is the squared norm of the sum of all basis squares. The third is the diagonal sum. -/
private def signature (t : FusionTable 4) : ℕ × ℕ × ℕ :=
  (t.normSq, ∑ j, (∑ i, t i i j)^2, ∑ i, t i i i)

private theorem signature_eq_of_iso {s t : FusionTable 4} (h : s.Isomorphic t) :
    signature s = signature t := by
  have hnorm := h.normSq_eq
  obtain ⟨e, he⟩ := h
  unfold signature
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · exact hnorm
  · apply Fintype.sum_equiv e
    intro j
    congr 1
    exact Fintype.sum_equiv e _ _ fun i => he i i j
  · exact Fintype.sum_equiv e _ _ fun i => he i i i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem signature_distinguishes :
    ∀ m n : Model, signature m.table = signature n.table → m = n := by decide +kernel

/-- Distinct rows of the catalogue represent distinct based-ring isomorphism classes. -/
theorem eq_of_table_isomorphic {m n : Model} (h : m.table.Isomorphic n.table) : m = n :=
  signature_distinguishes m n (signature_eq_of_iso h)

end Model
end CatLib.RankFour
