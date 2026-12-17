/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:03:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalSeparability
public import CatLib.FusionCategory.Frobenius.FiberPairing
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness

/-! # The residue pairing detects the Casimir scalar

For a strong monoidal specialization the transpose of a multiplication
pairing commutes with specialization up to the canonical comparison of
duals. The inverse copairing also specializes. On a connected étale
residue algebra its product with the retraction is nonzero, hence the
original scalar is a unit whenever the residue map detects units.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalSeparability
open CategoryTheory MonoidalCategory MonObj FrobeniusPairing
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Uniqueness
variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z : C}

/-- A cap detects arrows into the chosen right dual. -/
theorem eq_of_cap (q : ExactPairing X Y) {f g : Z ⟶ Y}
    (h : f ▷ X ≫ q.evaluation' = g ▷ X ≫ q.evaluation') : f = g := by
  let : HasRightDual X := ⟨Y⟩
  apply (cancel_mono (λ_ Y).inv).mp
  change f ▷ X ≫ ε_ X (Xᘁ) = g ▷ X ≫ ε_ X (Xᘁ) at h
  simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using!
    congrArg (tensorRightHomEquiv Z X (Xᘁ) (𝟙_ C)) h

/-- The coevaluation is uniquely determined by the evaluation. -/
theorem cup_eq_of_cap_eq (p q : ExactPairing X Y) (h : p.evaluation' = q.evaluation') :
    p.coevaluation' = q.coevaluation' := by
  have e : (rightDualIso p q).hom = 𝟙 Y := by
    apply eq_of_cap q
    rw [rightDualIso_evaluation, h, id_whiskerRight, Category.id_comp]
  simpa only [e, whiskerLeft_id, Category.comp_id] using rightDualIso_coevaluation p q

end Uniqueness

section Map
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [RightRigidCategory C] [RightRigidCategory D] (F : C ⥤ D) [F.Monoidal]
    {A : C} [MonObj A] (t : A ⟶ 𝟙_ C)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Transport the functional to the target tensor unit. -/
abbrev mapForm : F.obj A ⟶ 𝟙_ D := F.map t ≫ Functor.OplaxMonoidal.η F

omit [RightRigidCategory C] [RightRigidCategory D] in
theorem map_retraction (ht : η[A] ≫ t = 𝟙 _) : η[F.obj A] ≫ mapForm F t = 𝟙 _ := by
  rw [Functor.obj.η_def, mapForm, Category.assoc, ← F.map_comp_assoc, ht,
    F.map_id, Category.id_comp, Functor.Monoidal.ε_η]

/-- Comparison between the image of the right dual and the chosen
right dual of the image. -/
def mapDualIso (A : C) : F.obj (Aᘁ : C) ≅ (F.obj A)ᘁ :=
  rightDualIso (mapExactPairing F A (Aᘁ : C)) (HasRightDual.exact (X := F.obj A))

theorem map_toDual :
    F.map (toDual t) ≫ (mapDualIso F A).hom = toDual (mapForm F t) := by
  apply eq_of_cap (HasRightDual.exact (X := F.obj A))
  rw [comp_whiskerRight, Category.assoc, mapDualIso, rightDualIso_evaluation]
  change F.map (toDual t) ▷ F.obj A ≫ Functor.LaxMonoidal.μ F _ _ ≫
    F.map (ε_ A (Aᘁ)) ≫ Functor.OplaxMonoidal.η F =
    toDual (mapForm F t) ▷ F.obj A ≫ ε_ (F.obj A) ((F.obj A)ᘁ)
  rw [toDual_evaluation]
  rw [μ_natural_left_assoc, ← F.map_comp_assoc, toDual_evaluation,
    F.map_comp, Functor.obj.μ_def, mapForm, Category.assoc, Category.assoc]

theorem map_perfect_iff :
    IsIso (F.map (toDual t)) ↔ IsIso (toDual (mapForm F t)) := by
  rw [← map_toDual, isIso_comp_right_iff]

omit [RightRigidCategory D] in
/-- The inverse copairing computed before specialization is taken to
the inverse copairing for the specialized form. -/
theorem map_cup [IsIso (toDual t)] (q : ExactPairing (F.obj A) (F.obj A))
    (hq : q.evaluation' = μ[F.obj A] ≫ mapForm F t) :
    ε F ≫ F.map (exactPairing t).coevaluation' ≫ δ F A A = q.coevaluation' := by
  let := exactPairing t
  apply cup_eq_of_cap_eq (mapExactPairing F A A) q
  change Functor.LaxMonoidal.μ F A A ≫ F.map (ε_ A A) ≫ Functor.OplaxMonoidal.η F = _
  have cap : ε_ A A = μ[A] ≫ t := toDual_evaluation t
  rw [cap, hq, F.map_comp, Functor.obj.μ_def, mapForm, Category.assoc, Category.assoc]

end Map

section Residue
variable {k : Type*} [Field k] (R : Type*) {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [RightRigidCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Monoidal] {A : C} [MonObj A] (t : A ⟶ 𝟙_ C)
    (ht : η[A] ≫ t = 𝟙 _)

include ht

/-- Perfectness of the étale fiber gives invertibility after applying
the specialization functor. -/
theorem map_perfect (hE : IsConnectedEtaleAlgebraObject k (F.obj A)) :
    IsIso (F.map (toDual t)) :=
  (map_perfect_iff F t).mpr (FiberPairing.perfect k hE _ (map_retraction F t ht))

/-- Nonvanishing of the image of the closed Casimir follows from the
connected étale fiber. -/
theorem map_casimir_ne_zero [IsIso (toDual t)]
    (hE : IsConnectedEtaleAlgebraObject k (F.obj A)) :
    F.map ((exactPairing t).coevaluation' ≫ μ[A] ≫ t) ≠ 0 := by
  have he := map_retraction F t ht
  have cup := map_cup F t (FiberPairing.pairing k hE _ he)
    (FiberPairing.pairing_cap k hE _ he)
  have eq : Functor.LaxMonoidal.ε F ≫ F.map ((exactPairing t).coevaluation' ≫ μ[A] ≫ t) ≫
      Functor.OplaxMonoidal.η F =
      FiberPairing.cup k hE _ he ≫ μ[F.obj A] ≫ mapForm F t := by
    unfold FiberPairing.cup
    rw [← cup, Functor.obj.μ_def, mapForm]
    simp only [F.map_comp, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  obtain ⟨a, ha, h⟩ := FiberPairing.cup_mul k hE _ he
  intro hz
  rw [hz, Limits.zero_comp, Limits.comp_zero, ← Category.assoc _ μ[F.obj A], h,
    Linear.smul_comp, he] at eq
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  exact (smul_ne_zero ha (id_nonzero (𝟙_ D))) eq.symm

variable [CommRing R] [Algebra k R] [Preadditive C] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- For a scalar-generated unit endomorphism ring, detecting units on
the residue field suffices. Only semilinearity on scalar identities
is used. -/
theorem unit_scalar [IsIso (toDual t)] (φ : R →ₐ[k] k) (detects : ∀ a : R, φ a ≠ 0 → IsUnit a)
    (scalars : ∀ x : 𝟙_ C ⟶ 𝟙_ C, ∃ a : R, x = a • 𝟙 _)
    (mapScalar : ∀ a : R, F.map (a • 𝟙 (𝟙_ C)) = φ a • 𝟙 _)
    (hE : IsConnectedEtaleAlgebraObject k (F.obj A)) :
    ∃ a : R, IsUnit a ∧ (exactPairing t).coevaluation' ≫ μ[A] ≫ t = a • 𝟙 (𝟙_ C) := by
  obtain ⟨a, eq⟩ := scalars ((exactPairing t).coevaluation' ≫ μ[A] ≫ t)
  refine ⟨a, detects a (fun hz ↦ map_casimir_ne_zero F t ht hE ?_), eq⟩
  rw [eq, mapScalar, hz, zero_smul]

/-- Separability on the base follows from a perfect multiplication
pairing and connected étale reduction. -/
theorem separable_of_specialization [IsIso (toDual t)]
    (connected : ∀ x : 𝟙_ C ⟶ A, ∃ a : R, x = a • η[A])
    (φ : R →ₐ[k] k) (detects : ∀ a : R, φ a ≠ 0 → IsUnit a)
    (scalars : ∀ x : 𝟙_ C ⟶ 𝟙_ C, ∃ a : R, x = a • 𝟙 _)
    (mapScalar : ∀ a : R, F.map (a • 𝟙 (𝟙_ C)) = φ a • 𝟙 _)
    (hE : IsConnectedEtaleAlgebraObject k (F.obj A)) :
    IsSeparableAlgebraObject A :=
  separable R t ht connected (unit_scalar R F t ht φ detects scalars mapScalar hE)

/-- If specialization reflects isomorphisms, perfectness also follows
from the residue algebra. -/
theorem separable_of_conservative_specialization [F.ReflectsIsomorphisms]
    (connected : ∀ x : 𝟙_ C ⟶ A, ∃ a : R, x = a • η[A])
    (φ : R →ₐ[k] k) (detects : ∀ a : R, φ a ≠ 0 → IsUnit a)
    (scalars : ∀ x : 𝟙_ C ⟶ 𝟙_ C, ∃ a : R, x = a • 𝟙 _)
    (mapScalar : ∀ a : R, F.map (a • 𝟙 (𝟙_ C)) = φ a • 𝟙 _)
    (hE : IsConnectedEtaleAlgebraObject k (F.obj A)) :
    IsSeparableAlgebraObject A := by
  let := map_perfect F t ht hE
  let := isIso_of_reflects_iso (toDual t) F
  exact separable_of_specialization R F t ht connected φ detects scalars mapScalar hE

end Residue

end CatLib.Frobenius.LocalSeparability
