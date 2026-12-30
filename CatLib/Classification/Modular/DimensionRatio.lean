/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:55:30 +08:00
-/
module

public import CatLib.Classification.BraidedPerronCounts
public import CatLib.Classification.Modular.NondegenerateOrbit
public import CatLib.Classification.Modular.BraidedCounts

/-! # Counting the Perron fibers from the tensor and braided totals -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Entry
open CategoryTheory BraidedRealization LowRankModular
open scoped IntermediateField
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (a : Entry)

/-- Number of possible conjugate dimensions in a single orbit.
An empty tensor fiber is excluded in the counting formula below. -/
def dimensionRatio : ℕ := a.counts.1 / Realization.pseudoUnitaryCount a.laws

variable (pos : 0 < a.counts.1)
    (g : ∀ P : Realization.{1,0} ℂ a.laws,
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (P.conjugate σ.toRingEquiv).C)

include pos g in
theorem dimensionRatio_eq :
    a.dimensionRatio = Module.finrank ℚ ℚ⟮(a.table.globalFPDim : ℂ)⟯ := by
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp pos).1
  have h : a.counts.1 = Module.finrank ℚ ℚ⟮(a.table.globalFPDim : ℂ)⟯ *
      Realization.pseudoUnitaryCount a.laws := Realization.tensor_count_field x.out g
  rw [dimensionRatio,h,Nat.mul_div_cancel _ (x.out.pseudoUnitaryCount_pos (g x.out))]

include pos g in
private theorem divide {c d : ℕ}
    (f : ∀ _P : Realization.{1,0} ℂ a.laws,
      c = Module.finrank ℚ ℚ⟮(a.table.globalFPDim : ℂ)⟯ * d) :
    d = c / a.dimensionRatio := by
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp pos).1
  have fieldpos : 0 < Module.finrank ℚ ℚ⟮(a.table.globalFPDim : ℂ)⟯ :=
    by
      have e : a.counts.1 = Module.finrank ℚ ℚ⟮(a.table.globalFPDim : ℂ)⟯ *
          Realization.pseudoUnitaryCount a.laws := Realization.tensor_count_field x.out g
      rw [e] at pos
      exact (Nat.mul_pos_iff_of_pos_right (x.out.pseudoUnitaryCount_pos (g x.out))).mp pos
  rw [a.dimensionRatio_eq pos g,f x.out,Nat.mul_div_cancel_left d fieldpos]

include pos g in
theorem pseudoUnitaryBraided_eq :
    pseudoUnitaryCount a.laws = a.counts.2.1 / a.dimensionRatio :=
  divide a pos g fun P => braided_count_field P g

include pos g in
theorem pseudoUnitaryNondegenerate_eq (hi : a.rank ≤ 5) :
    nondegeneratePseudoCount a.laws = (entryCounts a).1 / a.dimensionRatio := by
  refine divide a pos g fun P => ?_
  let r (Q : Nondegenerate.{1,0} a.laws) : Nonempty (RibbonStructure Q.val.C) :=
    ribbon_through_five Q.property ((Nat.card_congr Q.val.labels.symm).trans_le
      ((Nat.card_fin _).trans_le hi))
  exact (Nat.card_congr (RibbonRealization.underlyingBraidedEquiv a.laws r)).trans
    (nondegenerate_count_field P g)

end CatLib.FusionTable.Entry
