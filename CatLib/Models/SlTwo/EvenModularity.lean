/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:28:25 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenMoves

/-! # Categorical modularity of the even part of SU(2) at odd level
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory FusionCenter Transitive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {k : ℕ}
attribute [local instance] Transitive.numberedEven
local notation "J" => Fin (k / 2 + 1)

/-- The Hopf links of the restricted ribbon are the corresponding
entries of the full SU(2) matrix. -/
theorem even_sMatrix (i j : J) :
    (evenRibbon k).sMatrix ℂ (evenLabels k i) (evenLabels k j) =
      (SlTwo.sMatrix k (evenWeight k i) (evenWeight k j) : ℂ) := by
  rw [even_matrix,EvenRows.matrix]

/-- Identify the two enumerations of even labels. -/
def evenWeightEquiv (n : ℕ) : Fin ((2*n+1)/2+1) ≃ evenWeights n := by
  let f : Fin ((2*n+1)/2+1) → evenWeights n := fun i =>
    ⟨evenWeight (2*n+1) i,mem_evenWeights_iff.mpr ⟨i.val,two_mul _⟩⟩
  apply Equiv.ofBijective f
  refine ⟨fun i j h => (evenWeight _).injective (congrArg Subtype.val h),?_⟩
  rintro ⟨a,ha⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (mem_evenWeight_image.mpr (mem_evenWeights_iff.mp ha))
  exact ⟨i,Subtype.ext hi⟩

/-- The categorical adjoint subcategory at every odd level is modular.
This transfers the real orthogonality calculation to its actual ribbon. -/
theorem even_modular (odd : k % 2 = 1) : (evenRibbon k).IsModular ℂ := by
  obtain ⟨n,rfl⟩ : ∃ n, k = 2*n+1 := ⟨k/2,by omega⟩
  let e := (evenWeightEquiv n).symm.trans (evenLabels (2*n+1))
  rw [RibbonStructure.isModular_iff_det_submatrix_ne_zero ℂ _ e,
    ← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
  have hu := (isUnit_evenSMatrix n).map Complex.ofRealHom.mapMatrix
  convert hu using 1
  ext i j
  obtain ⟨i,rfl⟩ := (evenWeightEquiv n).surjective i
  obtain ⟨j,rfl⟩ := (evenWeightEquiv n).surjective j
  simp only [Matrix.submatrix_apply,e,Equiv.trans_apply,Equiv.symm_apply_apply,even_sMatrix]
  rfl

end CatLib.SlTwo.SU2
