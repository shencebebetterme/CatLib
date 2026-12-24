/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:34:20 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.CoverKernel
public import CatLib.CategoryTheory.Homological.Relative.TensorDimension

/-! # Second relative self-extensions of the unit

The dimension reduction only needs vanishing in degree one,
scalar endomorphisms of the image of the unit and finiteness
of two Hom spaces in addition to the cover.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace AllowableExact
open Bar

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  {U : C ⥤ D} {L : D ⥤ C} [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (a : L ⊣ U) (k : Type*) [Field k] [Linear k C]


open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [MonoidalLinear k C]
  [MonoidalCategory D] [U.Monoidal] {K P V L₀ Q : C}
  {j : K ⟶ P} {π : P ⟶ 𝟙_ C} (h : AllowableExact U j π)
  (p : IsProjectiveRelativeTo U P)
  {i : L₀ ⟶ Q} {q : Q ⟶ V} (t : AllowableExact U i q) (s : IsProjectiveRelativeTo U Q)
  (W : C) (n : ℕ)
open Module

variable [Linear k D] [U.Linear k] (one : finrank k (U.obj (𝟙_ C) ⟶ U.obj (𝟙_ C)) = 1)
  (c : IsRelativeCover U π) (finite : HasFiniteLength P)
  [Subsingleton (relativeExt a (𝟙_ C) k (𝟙_ C) 1)]

include a h c finite one

omit [U.PreservesMonomorphisms] [U.PreservesEpimorphisms] [MonoidalPreadditive C]
  [MonoidalLinear k C] [MonoidalCategory D] [U.Monoidal] in
/-- The third term of the dimension formula vanishes. -/
theorem no_dual_kernel : Subsingleton (𝟙_ C ⟶ Kᘁ) := by
  let : Subsingleton (K ⟶ 𝟙_ C) := (c.kernelEquiv a k one finite h).injective.subsingleton
  let e : (K ⟶ 𝟙_ C) ≃ (𝟙_ C ⟶ Kᘁ) :=
    (Iso.homCongr (λ_ K).symm (Iso.refl _)).trans
      ((tensorRightHomEquiv _ K Kᘁ (𝟙_ C)).trans (Iso.homCongr (Iso.refl _) (λ_ _)))
  exact e.symm.injective.subsingleton

theorem finrank_second [FiniteDimensional k (P ⟶ Kᘁ)] [FiniteDimensional k (K ⟶ Kᘁ)] :
    finrank k (relativeExt a (𝟙_ C) k (𝟙_ C) 2) + finrank k (P ⟶ Kᘁ) =
      finrank k (K ⟶ Kᘁ) := by
  have := h.no_dual_kernel a k one c finite
  rw [(h.unitSecond a k c.projective).finrank_eq]
  have eq := h.finrank_first a k Kᘁ c.projective
  rwa [finrank_zero_of_subsingleton (M := (𝟙_ C ⟶ Kᘁ)), add_zero] at eq

end AllowableExact

end CatLib
