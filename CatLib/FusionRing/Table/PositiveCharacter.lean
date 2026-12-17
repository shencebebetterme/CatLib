/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:33:31 +08:00
-/
module

public import CatLib.FusionRing.BasedRingPowers
public import CatLib.FusionRing.Dimension.RegularCharacter
public import CatLib.FusionRing.Table.BasedRing
public import CatLib.FusionRing.Table.Spectral

/-! # The positive character of a fusion table

The regular algebra of a table satisfying `t.Laws u dual` is a unital based
ring. Its Frobenius–Perron character evaluates on the regular basis as
`i ↦ t.fpDim i`, the spectral radii of the table's fusion matrices.
See EGNO, *Tensor Categories*, Proposition 3.3.6.
-/

@[expose] public section
noncomputable section

namespace CatLib.FusionTable.Laws

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}
    (h : t.Laws u d)

include h in
/-- Transitivity of the regular action gives `∃ b, 0 < t i b j` for all `i,j`. -/
theorem regular_positive (i j : Fin n) : ∃ b, 0 < t i b j := by
  obtain ⟨b, hb⟩ := (h.basedRingData.isTransitive_of_unital h.basedRingData_isFusion.2 i j).1
  rw [h.basedRingData_coeff] at hb
  exact ⟨b, Nat.pos_of_ne_zero (fun e => hb (by rw [e, Nat.cast_zero]))⟩

/-- The canonical ring character `h.regularAlgebra →+* ℝ` of a valid fusion table. -/
def fpDimRingHom : h.regularAlgebra →+* ℝ :=
  h.basedRingData.fpDimRingHom h.basedRingData_isFusion.2
    (h.basedRingData.isTransitive_of_unital h.basedRingData_isFusion.2)

/-- The basis values `d i = h.fpDimRingHom (h.basis i)` are positive and
satisfy `d i * d j = ∑ k, (t i j k : ℝ) * d k`. -/
theorem dimensionCharacter_fpDimRingHom :
    t.DimensionCharacter (fun i => h.fpDimRingHom (h.basis i)) := by
  constructor
  · exact h.basedRingData.fpDim_basis_pos h.basedRingData_isFusion.2
      (h.basedRingData.isTransitive_of_unital h.basedRingData_isFusion.2)
  · intro i j
    rw [← map_mul, h.basis_mul, map_sum]
    simp [zsmul_eq_mul]

/-- The character of the regular algebra computes the spectral radius `t.fpDim i`. -/
theorem fpDimRingHom_basis (i : Fin n) : h.fpDimRingHom (h.basis i) = t.fpDim i :=
  (h.dimensionCharacter_fpDimRingHom.fpDim_eq i).symm

include h in
/-- The spectral dimension function `t.fpDim` is a positive dimension character. -/
theorem fpDim_dimensionCharacter : t.DimensionCharacter t.fpDim := by
  rw [← funext h.fpDimRingHom_basis]
  exact h.dimensionCharacter_fpDimRingHom

include h in
/-- Every fusion table admits a positive character, witnessed by `t.fpDim`. -/
theorem exists_dimensionCharacter : ∃ d, t.DimensionCharacter d :=
  ⟨t.fpDim, h.fpDim_dimensionCharacter⟩

end CatLib.FusionTable.Laws
