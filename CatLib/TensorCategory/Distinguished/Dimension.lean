/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:10:01 +08:00
-/
module

public import CatLib.TensorCategory.DominantEquivalence
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.TensorCategory.TensorStructure

/-! # Detecting the inverse of the distinguished object (EGNO 6.4.1)

The calculation on projective covers on p. 126 applies to all projectives.
Taking X = D in it computes every composition multiplicity of D ⊗ Dᘁ
directly. Consequently this object has the same class as the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits GrothendieckRing

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C]

/-- An epimorphism of objects of equal FP dimension is an isomorphism. -/
theorem FiniteTensorCategory.isIso_of_epi_of_fpDim_eq {X Y : C} (f : X ⟶ Y) [Epi f]
    (eq : fpDim k X = fpDim k Y) : IsIso f := by
  have seq : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have h := fpDim_shortExact k _ seq
  change fpDim k X = fpDim k (kernel f) + fpDim k Y at h
  have hz := (fpDim_eq_zero_iff k (kernel f)).mp (add_eq_right.mp (h.symm.trans eq))
  have := Preadditive.mono_of_isZero_kernel f hz
  exact isIso_of_mono_of_epi f

namespace IsDistinguishedObject
variable {D : C} (h : ∀ (T : C) [Projective T],
    Module.finrank k (T ⟶ D) = Module.finrank k (𝟙_ C ⟶ T))

include h

omit [IsAlgClosed k] in
/-- The projective Hom formula behind the permutation of p. 126. -/
theorem dual_rank_of_projective_ranks (P X : C) [Projective P] :
    Module.finrank k ((Pᘁ : C) ⟶ X) = Module.finrank k (P ⟶ D ⊗ (Xᘁ : C)) := by
  have := projective_tensor_right P X
  calc
    _ = Module.finrank k (𝟙_ C ⟶ P ⊗ X) :=
      ((Linear.homCongr k (ρ_ (Pᘁ : C)).symm (Iso.refl X)).trans
        (tensorLeftHomLinearEquiv k (𝟙_ C) P (Pᘁ : C) X)).finrank_eq
    _ = Module.finrank k (P ⊗ X ⟶ D) := (h _).symm
    _ = _ := (tensorRightHomLinearEquiv k P X (Xᘁ : C) D).finrank_eq

omit [IsAlgClosed k] in
/-- On every projective, maps into D ⊗ Dᘁ and into the unit have equal dimension. -/
theorem unit_rank_of_projective_ranks (P : C) [Projective P] :
    Module.finrank k (P ⟶ D ⊗ (Dᘁ : C)) = Module.finrank k (P ⟶ 𝟙_ C) := by
  have := projective_dual P
  rw [← dual_rank_of_projective_ranks k h, h]
  exact ((Linear.homCongr k (Iso.refl (𝟙_ C)) (λ_ (Pᘁ : C)).symm).trans
    ((tensorRightHomLinearEquiv k (𝟙_ C) P (Pᘁ : C) (𝟙_ C)).symm.trans
      (Linear.homCongr k (λ_ P) (Iso.refl (𝟙_ C))))).finrank_eq

/-- The projective multiplicity formula gives the unit class, including
all possible nonsplit extensions. -/
theorem tensor_dual_class_of_projective_ranks : of (D ⊗ (Dᘁ : C)) = of (𝟙_ C) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  apply (coordinates k).injective
  ext i
  rw [P.coordinates_eq_multiplicity k, P.coordinates_eq_multiplicity k]
  exact congrArg Nat.cast (unit_rank_of_projective_ranks k h (P.obj i))

/-- The coevaluation and evaluation are isomorphisms by the exact dimension test. -/
theorem invertible_of_projective_ranks (s : Simple D) : IsTensorInvertible D := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := RingCategory.simpleUnit (C := C) k
  obtain ⟨hm, he⟩ := coevaluation_mono_evaluation_epi D (Dᘁ : C) (id_nonzero _)
  have d := tensor_dual_class_of_projective_ranks k h
  have := FiniteTensorCategory.isIso_of_mono_of_fpDim_eq k (η_ D (Dᘁ : C)) (by
    rw [FiniteTensorCategory.fpDim_eq_dimensionCharacter,
      FiniteTensorCategory.fpDim_eq_dimensionCharacter, d])
  have := FiniteTensorCategory.isIso_of_epi_of_fpDim_eq k (ε_ D (Dᘁ : C)) (by
    rw [FiniteTensorCategory.fpDim_eq_dimensionCharacter,
      FiniteTensorCategory.fpDim_eq_dimensionCharacter, ← d, of_tensor, of_tensor,
      map_mul, map_mul, mul_comm])
  exact isTensorInvertible_of_pairing D (Dᘁ : C)

end IsDistinguishedObject
end CatLib
