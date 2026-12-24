/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:12:09 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.SplitSocle
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # The distinguished simple object of a finite tensor category (EGNO §6.4)

The dual of a projective cover of the unit is an indecomposable projective,
so its simple top exists and is unique up to isomorphism. For projective T,
the multiplicity of that cover in T counts both maps from T to its top and
maps from the unit into T. This computation does not use a pivotal structure.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [LocallyFinite k C]

/-- An indecomposable projective maps to a split simple in a line if it is
the cover of that simple, and otherwise only by zero. -/
theorem IsProjectiveCover.finrank_hom_of_indecomposable_of_split
    {P X : C} [Simple X] {p : P ⟶ X} (hp : IsProjectiveCover p)
    (split : Module.finrank k (X ⟶ X) = 1)
    {T : C} [Projective T] (h : Indecomposable T) :
    Module.finrank k (T ⟶ X) = if Nonempty (T ≅ P) then 1 else 0 := by
  split_ifs with e
  · obtain ⟨i⟩ := e
    rw [(Linear.homCongr k i (Iso.refl X)).finrank_eq, ← (hp.homToSimpleEquiv k X).finrank_eq]
    exact split
  · have : Subsingleton (T ⟶ X) := by
      apply subsingleton_of_forall_eq (0 : T ⟶ X)
      intro f
      by_contra hf
      have := epi_of_nonzero_to_simple hf
      exact e ((isProjectiveCover_of_indecomposable k h f).nonempty_iso k hp)
    exact Module.finrank_zero_of_subsingleton

/-- An indecomposable projective maps to a given simple in a line if it is
the cover of that simple, and otherwise only by zero. -/
theorem IsProjectiveCover.finrank_hom_of_indecomposable [IsAlgClosed k]
    {P X : C} [Simple X] {p : P ⟶ X} (hp : IsProjectiveCover p)
    {T : C} [Projective T] (h : Indecomposable T) :
    Module.finrank k (T ⟶ X) = if Nonempty (T ≅ P) then 1 else 0 :=
  hp.finrank_hom_of_indecomposable_of_split k (finrank_endomorphism_simple_eq_one k X) h

variable [MonoidalCategory C] [RigidCategory C]

include k in
/-- The two choices of unit cover and of its dual's simple quotient do not
affect the isomorphism class of the distinguished object. -/
theorem IsDistinguishedObject.nonempty_iso {D E : C}
    (hD : IsDistinguishedObject D) (hE : IsDistinguishedObject E) : Nonempty (D ≅ E) := by
  obtain ⟨sD, P, p, q, hp, hq⟩ := hD
  obtain ⟨sE, P', p', q', hp', hq'⟩ := hE
  obtain ⟨e⟩ := hp'.nonempty_iso k hp
  exact hq.simple_iso k hq' (dualIso e)

end

section
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteTensorCategory k C]

include k in
/-- The dual of a projective cover of the unit has a simple top. -/
theorem exists_distinguishedObject : ∃ D : C, IsDistinguishedObject D := by
  have := RingCategory.simpleUnit (C := C) k
  obtain ⟨P, p, hp⟩ := FiniteAbelianCategory.exists_cover (k := k) (𝟙_ C)
  have := hp.projective
  have := projective_dual P
  have ind := indecomposable_rightDual (hp.indecomposable k)
  obtain ⟨i, q, hq⟩ := (LocallyFinite.finite_length (k := k) (Pᘁ : C)).exists_epi_simple ind.1
  exact ⟨i.rep, inferInstance, P, p, q, hp, isProjectiveCover_of_indecomposable k ind q⟩

end

namespace IsDistinguishedObject
variable (k : Type*) [Field k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] {D : C} (hD : IsDistinguishedObject D)

include hD in
/-- For indecomposable T, the common dimension is one precisely when
T is the right dual of the unit cover. -/
theorem finrank_hom_of_indecomposable {T : C} [Projective T] (h : Indecomposable T) :
    Module.finrank k (T ⟶ D) = Module.finrank k (𝟙_ C ⟶ T) := by
  have d := hD.finrank_end k
  have u : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 :=
    (End.linearEquiv (R := k) (X := 𝟙_ C)).finrank_eq.symm.trans
      (Module.finrank_of_bijective_algebraMap (RingCategory.unit_scalars (k := k) (C := C)))
  obtain ⟨sD, P, p, q, hp, hq⟩ := hD
  have := RingCategory.simpleUnit (C := C) k
  have := projective_leftDual T
  let A : C := ᘁT
  let e : (A ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ C ⟶ T) :=
    Linear.homCongr k (λ_ A).symm (Iso.refl _) ≪≫ₗ
      tensorRightHomLinearEquiv k (𝟙_ C) A T (𝟙_ C) ≪≫ₗ
        Linear.homCongr k (Iso.refl _) (λ_ T)
  have iff : Nonempty (T ≅ (Pᘁ : C)) ↔ Nonempty (A ≅ P) := by
    constructor
    · rintro ⟨i⟩
      exact ⟨leftDualIso (LeftRigidCategory.leftDual T).exact (exactPairingCongrRight (X := P) i)⟩
    · rintro ⟨i⟩
      exact ⟨rightDualIso (exactPairingCongrLeft (Y := T) i.symm) (RightRigidCategory.rightDual P).exact⟩
  rw [← e.finrank_eq, hq.finrank_hom_of_indecomposable_of_split k d h,
    hp.finrank_hom_of_indecomposable_of_split k u (indecomposable_leftDual h),
    if_congr iff rfl rfl]

include hD in
/-- For a projective T the multiplicity of the distinguished cover counts
both maps to the distinguished object and maps from the tensor unit. -/
theorem finrank_hom (T : C) [pt : Projective T] :
    Module.finrank k (T ⟶ D) = Module.finrank k (𝟙_ C ⟶ T) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ :=
    (LocallyFinite.finite_length (k := k) T).exists_indecomposable_decomposition
  have := Projective.of_iso e pt
  rw [(Linear.homCongr k e (Iso.refl D)).finrank_eq,
    (Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq,
    (biproductHomLinearEquiv k V D).finrank_eq, (homBiproductLinearEquiv k (𝟙_ C) V).finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  let r : Retract (V i) (⨁ V) := ⟨biproduct.ι V i, biproduct.π V i, by simp⟩
  have := r.projective
  exact hD.finrank_hom_of_indecomposable k (hV i)

end IsDistinguishedObject
end CatLib
