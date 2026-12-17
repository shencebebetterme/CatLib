/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:10:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import CatLib.CategoryTheory.Abelian.Fitting
public import CatLib.TensorCategory.ChevalleyCriterion
public import CatLib.TensorCategory.Pivotal.Basic

/-! # Duality on indecomposable projectives (EGNO §6.4)

In a rigid category both duals preserve indecomposability. A simple
quotient of an indecomposable projective of finite length identifies its
unique simple top. These facts require no splitness of the simple objects.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C]

section Projective
variable [MonoidalCategory C] [RigidCategory C]

/-- Left duals of projectives are projective by the other triangle identity. -/
theorem projective_leftDual (X : C) [Projective X] : Projective (ᘁX : C) := by
  let Y : C := ᘁX
  have := projective_tensor_right X Y
  have := projective_tensor_left Y (X ⊗ Y)
  let r : Retract Y (Y ⊗ (X ⊗ Y)) :=
    { i := (λ_ Y).inv ≫ η_ Y X ▷ Y ≫ (α_ Y X Y).hom
      r := Y ◁ ε_ Y X ≫ (ρ_ Y).hom
      retract := by simp }
  exact r.projective

end Projective

variable [Abelian C]

private noncomputable def pairBiprodIso (V : WalkingPair → C) :
    ⨁ V ≅ V .left ⊞ V .right :=
  let W := pairFunction (V .left) (V .right)
  let h : V = W := funext fun j => by cases j <;> rfl
  eqToIso (congrArg (fun U : WalkingPair → C => ⨁ U) h) ≪≫
    biprod.uniqueUpToIso _ _ ((Bicone.toBinaryBiconeIsBilimit _).symm (biproduct.isBilimit W))

section Duality
variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- Dualizing a binary decomposition of the right dual exhibits a binary
decomposition of the original object. -/
theorem indecomposable_rightDual {X : C} (h : Indecomposable X) : Indecomposable (Xᘁ : C) := by
  refine ⟨fun z => h.1 ((isZero_iff_of_exactPairing X Xᘁ).mpr z), ?_⟩
  intro A B e
  let V := pairFunction A B
  let D := fun j => ᘁ(V j)
  let d := hasLeftDualOfBiproduct V (e ≪≫ (pairBiprodIso V).symm)
  let a : X ≅ ⨁ D := leftDualIso (RightRigidCategory.rightDual X).exact d.exact
  exact (h.2 _ _ (a ≪≫ pairBiprodIso D)).imp
    (isZero_iff_of_exactPairing (ᘁA) A).mp (isZero_iff_of_exactPairing (ᘁB) B).mp

/-- Left dualization likewise preserves indecomposable objects. -/
theorem indecomposable_leftDual {X : C} (h : Indecomposable X) : Indecomposable (ᘁX : C) := by
  refine ⟨fun z => h.1 ((isZero_iff_of_exactPairing (ᘁX) X).mp z), ?_⟩
  intro A B e
  let V := pairFunction A B
  let D := fun j => (V j)ᘁ
  let d := hasRightDualOfBiproduct V (e ≪≫ (pairBiprodIso V).symm)
  let a : X ≅ ⨁ D := rightDualIso (LeftRigidCategory.leftDual X).exact d.exact
  exact (h.2 _ _ (a ≪≫ pairBiprodIso D)).imp
    (isZero_iff_of_exactPairing A Aᘁ).mpr (isZero_iff_of_exactPairing B Bᘁ).mpr

end Duality

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]

include k in
/-- Any epimorphism from an indecomposable projective onto a simple is a cover.
Lifting in both directions gives an endomorphism fixing the quotient, so
Fitting's lemma rules out the nilpotent alternative. -/
theorem isProjectiveCover_of_indecomposable {P X : C} [Projective P] [Simple X]
    (h : Indecomposable P) (p : P ⟶ X) [Epi p] : IsProjectiveCover p := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro Q q hQ eq
  obtain ⟨a, ha⟩ := Projective.factors p q
  obtain ⟨b, hb⟩ := Projective.factors q p
  let u := End.of (a ≫ b)
  have fix (n : ℕ) : (u ^ n).asHom ≫ p = p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, End.mul_asHom, Category.assoc, ih]
      change (a ≫ b) ≫ p = p
      rw [Category.assoc, hb, ha]
  have hu : IsUnit u := by
    refine ((LocallyFinite.finite_length (k := k) P).isUnit_or_isNilpotent h u).resolve_right ?_
    rintro ⟨n, hn⟩
    have hp := fix n
    rw [hn, End.zero_asHom, zero_comp] at hp
    exact Simple.not_isZero X (IsZero.of_epi_eq_zero p hp.symm)
  have : IsIso (a ≫ b) := (isUnit_iff_isIso u).mp hu
  exact ⟨b, epi_of_epi a b, hb⟩

include k in
/-- Isomorphic projective covers have isomorphic simple tops. -/
theorem IsProjectiveCover.simple_iso {P Q X Y : C} [Simple X] [Simple Y]
    {p : P ⟶ X} {q : Q ⟶ Y} (hp : IsProjectiveCover p) (hq : IsProjectiveCover q)
    (e : P ≅ Q) : Nonempty (X ≅ Y) := by
  have := hq.epi
  obtain ⟨f, hf⟩ := (hp.homToSimpleEquiv k Y).surjective (e.hom ≫ q)
  change p ≫ f = e.hom ≫ q at hf
  have : Epi f := epi_of_epi_fac hf
  have nz : f ≠ 0 := fun hz => Simple.not_isZero Y (IsZero.of_epi_eq_zero f hz)
  have := isIso_of_hom_simple nz
  exact ⟨asIso f⟩

end CatLib
