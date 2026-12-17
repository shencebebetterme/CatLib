/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.FusionCategory.Grothendieck.FusionRules
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Left and right duals in a semisimple multitensor category -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CatLib
variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Between finite sums of simples, a nonzero matrix entry gives a nonzero map back
by inverting the entry between the corresponding simple summands. -/
theorem IsFiniteSemisimple.exists_reverse {X Y : C} (hx : IsFiniteSemisimple X)
    (hy : IsFiniteSemisimple Y) {f : X ⟶ Y} (hf : f ≠ 0) : ∃ g : Y ⟶ X, g ≠ 0 := by
  classical
  obtain ⟨n, v, hv, ⟨e⟩⟩ := hx
  obtain ⟨m, w, hw, ⟨d⟩⟩ := hy
  let F := e.inv ≫ f ≫ d.hom
  have nz : ∃ i j, biproduct.ι v i ≫ F ≫ biproduct.π w j ≠ 0 := by
    by_contra! h
    have eq : F = 0 := by
      apply biproduct.hom_ext'
      intro i
      apply biproduct.hom_ext
      intro j
      simpa using h i j
    exact hf (by simpa [F] using congrArg (fun g => e.hom ≫ g ≫ d.inv) eq)
  obtain ⟨i, j, h⟩ := nz
  let := hv i
  let := hw j
  let u := biproduct.ι v i ≫ F ≫ biproduct.π w j
  have : IsIso u := isIso_of_hom_simple h
  refine ⟨d.hom ≫ biproduct.π w j ≫ inv u ≫ biproduct.ι v i ≫ e.inv, fun z => ?_⟩
  have zin : inv u = 0 := by
    simpa using congrArg (fun g => biproduct.ι w j ≫ d.inv ≫ g ≫ e.hom ≫ biproduct.π v i) z
  exact id_nonzero _ (by rw [← IsIso.hom_inv_id u, zin, comp_zero])

/-- For a finite semisimple object, `dimₖ End(Y) = 1` implies that `Y` is simple. -/
theorem IsFiniteSemisimple.simple_of_end_finrank_one (k : Type*) [Field k] [Linear k C]
    {Y : C} (hy : IsFiniteSemisimple Y)
    (h : Module.finrank k (Y ⟶ Y) = 1) : Simple Y := by
  have dim : Module.finrank k (End Y) = 1 := End.linearEquiv.finrank_eq.trans h
  have : FiniteDimensional k (End Y) := FiniteDimensional.of_finrank_pos (by omega)
  have : Nontrivial (End Y) := (Module.finrank_pos_iff (R := k)).mp (by omega)
  apply hy.simple_of_scalar_end k
  refine ⟨(algebraMap k _).injective, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Algebra.linearMap k (End Y)) (by rw [Module.finrank_self, dim])).mp (algebraMap k _).injective

variable (k : Type*) [Field k] [IsAlgClosed k] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsMultitensorCategory k C]

/-- The two adjunctions of an exact pairing identify the endomorphism spaces. -/
private def endPair (X Y : C) [ExactPairing X Y] : (Y ⟶ Y) ≃ₗ[k] (X ⟶ X) :=
  (Linear.homCongr k (ρ_ Y).symm (Iso.refl _)) ≪≫ₗ
  tensorLeftHomLinearEquiv k (𝟙_ C) X Y Y ≪≫ₗ
  (tensorRightHomLinearEquiv k (𝟙_ C) X Y X).symm ≪≫ₗ
  Linear.homCongr k (λ_ X) (Iso.refl _)

include k in
/-- Both duals of a simple are simple whenever the two dual objects are semisimple. -/
theorem simple_duals_of_semisimple (X : C) [Simple X] (hl : IsFiniteSemisimple (ᘁX))
    (hr : IsFiniteSemisimple (Xᘁ)) : Simple (ᘁX) ∧ Simple (Xᘁ) :=
  ⟨hl.simple_of_end_finrank_one k ((endPair k (ᘁX : C) X).symm.finrank_eq.trans (finrank_endomorphism_simple_eq_one k X)),
    hr.simple_of_end_finrank_one k ((endPair k X (Xᘁ : C)).finrank_eq.trans (finrank_endomorphism_simple_eq_one k X))⟩

include k in
private theorem simple_dual_iso (ss : ∀ X : C, IsFiniteSemisimple X) (X : C) [Simple X] :
    Nonempty ((ᘁX : C) ≅ (Xᘁ : C)) := by
  obtain ⟨hl, hr⟩ := simple_duals_of_semisimple k X (ss _) (ss _)
  obtain ⟨g, hg⟩ := (ss _).exists_reverse (ss _)
    ((exactPairing_maps_ne_zero X (Xᘁ : C) (id_nonzero X)).1)
  let E := tensorLeftHomEquiv (Xᘁ : C) (ᘁX : C) X (𝟙_ C)
  let f : (Xᘁ : C) ⟶ (ᘁX : C) := E g ≫ (ρ_ _).hom
  have hf : f ≠ 0 := by
    intro h
    have z : E g = 0 := by simpa [f] using congrArg (· ≫ (ρ_ _).inv) h
    apply hg
    rw [← E.symm_apply_apply g, z]
    simp [E, tensorLeftHomEquiv]
  have : IsIso f := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

include k in
/-- EGNO 4.8.1. The two duals are isomorphic for every object of a semisimple
multitensor category, allowing infinitely many simple isomorphism classes. -/
theorem semisimple_leftDual_iso_rightDual (ss : ∀ X : C, IsFiniteSemisimple X) (X : C) :
    Nonempty ((ᘁX : C) ≅ (Xᘁ : C)) := by
  classical
  obtain ⟨n, v, hv, ⟨e⟩⟩ := ss X
  let (j : Fin n) : Simple (v j) := hv j
  let h (j : Fin n) := simple_dual_iso k ss (v j)
  let l := hasLeftDualOfBiproduct v e
  let r := hasRightDualOfBiproduct v e
  refine ⟨leftDualIso (LeftRigidCategory.leftDual X).exact l.exact ≪≫ ?_ ≪≫
    rightDualIso r.exact (RightRigidCategory.rightDual X).exact⟩
  exact biproduct.mapIso fun j => (h j).some

include k in
/-- The second conclusion of 4.8.1 identifies each object with its double dual. -/
theorem semisimple_iso_doubleDual (ss : ∀ X : C, IsFiniteSemisimple X) (X : C) :
    Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) := by
  obtain ⟨e⟩ := semisimple_leftDual_iso_rightDual k ss (Xᘁ : C)
  exact ⟨leftDualIso (RightRigidCategory.rightDual X).exact (LeftRigidCategory.leftDual (Xᘁ : C)).exact ≪≫ e⟩

end CatLib
