/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:37:01 +08:00
-/
import CatLib.FusionRing.Table.MultiplicityBounds
import CatLib.FusionRing.RankThree.Character

/-! The positive character and multiplicity estimates require only fusion-ring imports. -/

assert_not_exists CatLib.FusionCategory CatLib.fusionGlobalFPDim

open CatLib

namespace Tests.FusionTablePositiveCharacter

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {dual : Fin n → Fin n}
    (h : t.Laws u dual)

include h in
-- The original existence API and the spectral formula give a unique character.
example : ∃! d, t.DimensionCharacter d := by
  obtain ⟨d, hd⟩ := h.exists_dimensionCharacter
  exact ⟨d, hd, fun _ he => he.unique hd⟩

include h in
-- The table's spectral row computes the image of its unit in the regular algebra.
example : t.fpDim u = 1 := by
  rw [← h.fpDimRingHom_basis, h.basis_unit, map_one]

include h in
-- Multiplicities are bounded by the positive ring map on the regular basis.
example (i j k : Fin n) : (t i j k : ℝ) ≤ h.fpDimRingHom (h.basis i) := by
  rw [h.fpDimRingHom_basis]
  exact h.coefficient_le_fpDim i j k

-- In the pointed table for the cyclic group of order three every label has dimension one.
example (i : Fin 3) : RankThree.pointedTable.fpDim i = 1 := by
  have one : RankThree.pointedTable.DimensionCharacter (fun _ => 1) := by
    constructor
    · intro j
      exact one_pos
    · intro j k
      simp [RankThree.pointedTable, FusionTable.ofAdd]
  exact one.fpDim_eq i

-- The self-dual presentation uses the canonical row of the same regular algebra.
example (p : RankThree.Parameters) (i : Fin 3) :
    let laws := (RankThree.selfDualTable_laws _ _ _ _).mpr p.assoc
    laws.fpDimRingHom (laws.basis i) = p.dimension i := by
  intro laws
  exact laws.fpDimRingHom_basis i

#print axioms CatLib.FusionTable.Laws.regular_positive
#print axioms CatLib.FusionTable.Laws.fpDim_dimensionCharacter
#print axioms CatLib.FusionTable.Laws.exists_dimensionCharacter
#print axioms CatLib.FusionTable.Laws.coefficient_le_min_fpDim
#print axioms CatLib.RankThree.Parameters.dimension_character

end Tests.FusionTablePositiveCharacter
