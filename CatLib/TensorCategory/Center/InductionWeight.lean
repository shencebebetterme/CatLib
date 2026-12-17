/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:44:19 +08:00
-/
module

public import CatLib.TensorCategory.Center.InductionRanks
public import CatLib.TensorCategory.DominantEquivalence

/-! # Frobenius–Perron dimension of the underlying induction end

For the projective cover Pⱼ of each simple Sⱼ, rigidity turns the j-th
summand of the end calculation into the multiplicity of Sᵢ in
(Pⱼ ⊗ V) ⊗ Sⱼᘁ. Summing first in i is precisely the weighted projective
cover calculation on p. 168 of EGNO.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C]
    [IsAlgClosed k] [FiniteTensorCategory k C]

open GrothendieckRing FiniteTensorCategory
attribute [local instance 2000] RightRigidCategory.rightDual

/-- The character of any object, computed by testing against its projective covers. -/
theorem SimpleProjectiveCovers.fpDim_sum_hom [Fintype (SimpleClass C)]
    (P : SimpleProjectiveCovers C) (V : C) :
    FiniteTensorCategory.fpDim k V = ∑ i : SimpleClass C, (Module.finrank k (P.obj i ⟶ V) : ℝ) * FiniteTensorCategory.fpDim k i.rep := by
  simp only [FiniteTensorCategory.fpDim_eq_dimensionCharacter]
  change (compositionPositiveBasis k).fpDim (of V) = _
  rw [PositiveBasis.fpDim_eq_sum_coordinates]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (coordinates k (of V) i : ℝ) * dimensionCharacter k (compositionBasis k i) = _
  rw [P.coordinates_eq_multiplicity k, Int.cast_natCast, compositionBasis_apply]
  rfl

namespace CentralEnd
variable {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)

include adj in
/-- Formula for the underlying object of the right adjoint, valid in all
characteristics. The choice of right adjoint does not affect the result. -/
theorem fpDim_induction_underlying (V : C) :
    fpDim k (I.obj V).1 = globalFPDim k C * fpDim k V := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  rw [P.fpDim_sum_hom k (I.obj V).1]
  simp_rw [finrank_hom_induction k P (split_of_isAlgClosed C k) adj, Nat.cast_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  change _ = (∑ j : SimpleClass C, P.fpDim k j.rep * P.fpDim k (P.obj j)) * fpDim k V
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (i : SimpleClass C) : Module.finrank k (P.obj i ⊗ j.rep ⟶ P.obj j ⊗ V) =
      Module.finrank k (P.obj i ⟶ (P.obj j ⊗ V) ⊗ j.repᘁ) :=
    (tensorRightHomLinearEquiv k (P.obj i) j.rep (j.repᘁ) (P.obj j ⊗ V)).finrank_eq
  simp_rw [h]
  rw [← P.fpDim_sum_hom k, fpDim_eq_dimensionCharacter, of_tensor, of_tensor, map_mul,
    map_mul, P.fpDim_eq_dimensionCharacter k, P.fpDim_eq_dimensionCharacter k,
    fpDim_eq_dimensionCharacter]
  have e : dimensionCharacter k (of (j.repᘁ : C)) = dimensionCharacter k (of j.rep) :=
    GrothendieckRing.fpDim_dual k j.rep
  rw [e]
  ring

end CentralEnd
end CatLib
