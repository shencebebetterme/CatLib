/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:12:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReversePivot
public import CatLib.FusionCategory.Sphericalization.BalancedFusion
public import CatLib.FusionCategory.Sphericalization.CanonicalFourthDual
public import CatLib.TensorCategory.Pivotal.Restriction
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Transport from a spherical category along a tensor functor

The two closures of a transported pivotal component are the original
two scalar dimensions. If the functor takes simples to simples, the
resulting comparisons thus satisfy the normalization for the target's
sphericalization. This does not require preservation of the canonical
fourth dual by arbitrary tensor functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory MonoidalCategory FusionCenter Frobenius.PivotalTransport
open Functor.LaxMonoidal
attribute [local instance 2000] RightRigidCategory.rightDual
set_option backward.isDefEq.respectTransparency false

variable {T E : Type*} [Category* T] [Category* E] [FusionCategory ℂ T] [FusionCategory ℂ E]

/-- Reversing the two pairings computes the other closure of a lift. -/
theorem dual_trace (X : T) (P : Pairings X) :
    quantumDimension ℂ (rightAdjointMate P.liftIso.inv) =
      quantumDimension ℂ P.swap.liftIso.hom := by
  apply quantumDimension_conjugate ℂ P.firstIso
  change P.firstIso.hom ≫ P.firstIso.inv ≫ P.secondIso.invᘁ =
    (P.firstIso.invᘁ ≫ P.secondIso.inv)ᘁ ≫ (doubleDual T).map P.firstIso.hom
  rw [Iso.hom_inv_id_assoc, comp_rightAdjointMate, Category.assoc]
  change _ = P.secondIso.invᘁ ≫ (doubleDual T).map P.firstIso.inv ≫ _
  rw [← Functor.map_comp, Iso.inv_hom_id, (doubleDual T).map_id]
  exact (Category.comp_id _).symm

variable (F : T ⥤ E) [F.Monoidal] (p : PivotalStructure T)

/-- The comparison on the image of an object, with the target's chosen dual. -/
def transportPivot (X : T) : F.obj X ≅ (doubleDual E).obj (F.obj X) :=
  (push F (paired p X)).liftIso

theorem transportPivot_natural {X Y : T} (f : X ⟶ Y) :
    F.map f ≫ (transportPivot F p Y).hom =
      (transportPivot F p X).hom ≫ (doubleDual E).map (F.map f) := by
  obtain ⟨g,hg⟩ := (compatible_iff _ _ _).mpr (paired_natural p f)
  exact push_natural F _ _ _ g hg

theorem transportPivot_tensor (X Y : T) :
    μ F X Y ≫ (transportPivot F p (X ⊗ Y)).hom =
      ((transportPivot F p X).hom ⊗ₘ (transportPivot F p Y).hom) ≫
      (doubleDualTensor (F.obj X) (F.obj Y)).hom ≫ (doubleDual E).map (μ F X Y) := by
  obtain ⟨g,hg⟩ := (compatible_iff _ _ _).mpr (paired_tensor p X Y)
  have e := push_natural F _ _ _ g hg
  rw [F.map_id, Category.id_comp, (doubleDual E).map_id, Category.comp_id] at e
  unfold transportPivot
  rw [← e]
  exact push_tensor F _ _

variable [F.Additive] [F.Linear ℂ]

theorem push_dimension {X : T} (P : Pairings X) :
    quantumDimension ℂ (push F P).liftIso.hom = quantumDimension ℂ P.liftIso.hom := by
  let := P.forward
  let := P.backward
  exact (CanonicalAlgebra.pairings_trace ℂ _).trans
    ((pairingTrace_map ℂ F (a := P.forward) (b := P.backward)).trans
      (CanonicalAlgebra.pairings_trace ℂ _).symm)

theorem transportPivot_dimension (X : T) :
    quantumDimension ℂ (transportPivot F p X).hom = pivotalDimension ℂ p X := by
  rw [transportPivot, push_dimension, paired, Pairings.liftIso_ofLift]
  rfl

theorem transportPivot_balanced (hs : p.IsSpherical) (X : T) :
    FusionCenter.Balanced (transportPivot F p X) := by
  apply (TensorCategory.unitEndEquiv (k := ℂ) (C := E)).symm.injective
  change quantumDimension ℂ (push F (paired p X)).liftIso.hom =
    quantumDimension ℂ (rightAdjointMate (push F (paired p X)).liftIso.inv)
  rw [dual_trace, push_dimension]
  change _ = quantumDimension ℂ (push F (paired p X).swap).liftIso.hom
  rw [push_dimension, ← dual_trace, paired, Pairings.liftIso_ofLift]
  have h := hs X
  unfold PivotalStructure.dim at h
  rw [pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) X] at h
  exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := T)).symm h

variable [Fintype (SimpleClass E)]
  (hs : p.IsSpherical) (simpF : ∀ X : T, Simple X → Simple (F.obj X))

include hs simpF in
theorem transportPivot_normalized (X : T) :
    (transportPivot F p X).hom ≫ (doubleDual E).map (transportPivot F p X).hom =
      (SphericalCover.fourthSquare (comparison (C := E))).hom.app (F.obj X) := by
  rw [← canonicalFourthDual_eq_square ℂ comparison (fun i => balanced_simple i.rep)]
  apply Semisimple.map_ext_simple F (IsMultifusionCategory.semisimple ℂ X)
  intro i f
  let : Simple (F.obj i.rep) := simpF i.rep inferInstance
  rw [← Category.assoc, transportPivot_natural, Category.assoc, ← Functor.map_comp,
    transportPivot_natural, Functor.map_comp,
    show F.map f ≫ _ = _ from (canonicalFourthDual (C := E) ℂ).hom.naturality (F.map f),
    canonicalFourthDual_app ℂ _ (transportPivot_balanced F p hs i.rep), Category.assoc]
  rfl

end CatLib.BalancedCover
