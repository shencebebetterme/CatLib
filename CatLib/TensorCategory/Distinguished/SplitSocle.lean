/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:00:15 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.Duality
public import CatLib.TensorCategory.ProjectiveSocle

/-! # Scalar endomorphisms of the distinguished object

The socle argument of EGNO §7.18 only needs the given simple
subobject to have scalar endomorphisms. For the distinguished
cover this subobject is the tensor unit over the original field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MonoidalCategory
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]

/-- Split-socle version of `HopfBimodule.scalar_top_socle`.
The proof of the original lemma is due to Ce Shen. -/
theorem IsProjectiveCover.scalar_top_socle_of_split
    {P S X : C} [Simple S] [Simple X] {p : P ⟶ X}
    (hp : IsProjectiveCover p) (i : S ⟶ P) [Mono i]
    (split : Function.Surjective (algebraMap k (End S))) (a : P ⟶ P) :
    ∃ r : k, i ≫ a = r • i ∧ a ≫ p = r • p := by
  have := hp.projective
  have := injective_of_projective P
  obtain ⟨r, hr⟩ : ∃ r : k, i ≫ a = r • i := by
    by_cases ha : i ≫ a = 0
    · exact ⟨0, by simp [ha]⟩
    have := mono_of_nonzero_from_simple ha
    have hs : Simple (Subobject.mk i : C) := Simple.of_iso (Subobject.underlyingIso i)
    have ht : Simple (Subobject.mk (i ≫ a) : C) := Simple.of_iso (Subobject.underlyingIso _)
    have h := (LocallyFinite.finite_length (k := k) P).simple_subobject_le
      (hp.indecomposable k) _ _ ht hs
    obtain ⟨r, hr⟩ := split
      (End.of (Subobject.ofMkLEMk _ _ h))
    refine ⟨r, ?_⟩
    have h' : r • 𝟙 S = Subobject.ofMkLEMk _ _ h := congrArg End.asHom hr
    rw [← Category.id_comp i, ← Linear.smul_comp, h', Subobject.ofMkLEMk_comp, Category.id_comp]
  refine ⟨r, hr, ?_⟩
  by_contra hn
  let b := a - r • 𝟙 P
  have nz : b ≫ p ≠ 0 := by simpa [b, Preadditive.sub_comp, Linear.smul_comp, sub_eq_zero] using hn
  have := epi_of_nonzero_to_simple nz
  have := hp.epi_of_comp k b
  have := isIso_of_epi_end k b
  have hz : i ≫ b = 0 := by simp [b, Preadditive.comp_sub, Linear.comp_smul, hr]
  exact Simple.not_isZero S (IsZero.of_mono_eq_zero _ hz)

theorem IsProjectiveCover.top_split {P S X : C} [Simple S] [Simple X] {p : P ⟶ X}
    (hp : IsProjectiveCover p) (i : S ⟶ P) [Mono i]
    (split : Function.Surjective (algebraMap k (End S))) :
    Function.Surjective (algebraMap k (End X)) := by
  intro f
  have := hp.epi
  have := hp.projective
  let a := Projective.factorThru (p ≫ f.asHom) p
  obtain ⟨r, _, h⟩ := hp.scalar_top_socle_of_split k i split a
  refine ⟨r, End.ext ((cancel_epi p).mp ?_)⟩
  change p ≫ (r • 𝟙 X) = p ≫ f.asHom
  rw [Linear.comp_smul, comp_id, ← h, Projective.factorThru_comp]

/-- No algebraic-closure hypothesis is needed to split this particular simple. -/
theorem IsDistinguishedObject.scalars {D : C} (hD : IsDistinguishedObject D) :
    Function.Bijective (algebraMap k (End D)) := by
  obtain ⟨sD, P, p, q, hp, hq⟩ := hD
  have := RingCategory.simpleUnit (C := C) k
  have := hp.epi
  let e : (P ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ C ⟶ (Pᘁ : C)) :=
    Linear.homCongr k (λ_ P).symm (Iso.refl _) ≪≫ₗ
      tensorRightHomLinearEquiv k (𝟙_ C) P (Pᘁ) (𝟙_ C) ≪≫ₗ
        Linear.homCongr k (Iso.refl _) (λ_ (Pᘁ))
  have n : e p ≠ 0 := (map_ne_zero_iff e e.injective).mpr
    (fun z => Simple.not_isZero _ (IsZero.of_epi_eq_zero p z))
  have := mono_of_nonzero_from_simple n
  exact ⟨(algebraMap k (End D)).injective,
    hq.top_split k (e p) (RingCategory.unit_scalars (C := C) (k := k)).surjective⟩

theorem IsDistinguishedObject.finrank_end {D : C} (hD : IsDistinguishedObject D) :
    Module.finrank k (D ⟶ D) = 1 :=
  (End.linearEquiv (R := k) (X := D)).finrank_eq.symm.trans
    (Module.finrank_of_bijective_algebraMap (hD.scalars k))

end CatLib
