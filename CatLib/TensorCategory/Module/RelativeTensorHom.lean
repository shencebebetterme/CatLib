/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:28:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualRightModule
public import CatLib.TensorCategory.Module.FiniteModules
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The tensor–Hom correspondence over an algebra (EGNO 7.8.24)

Both `M` and `N` are right modules, as in the errata. The dual factor `ᘁN.A`
carries the left action of Remark 7.8.6(i). Under tensor–dual adjunction the
two sides of the balancing equation become the two sides of right linearity.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules

open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
    (M N : RightModules A) [HasLeftDual N.A]

local notation "D" => (ᘁN.A : C)

/-- Uncurrying the composite with the action on `X ⊗ N` moves the action
across the evaluation pairing to the left action on the dual. -/
private theorem uncurry_action {X : C} (g : M.A ⟶ X ⊗ N.A) :
    (tensorRightHomEquiv (M.A ⊗ A) D N.A X).symm (g ▷ A ≫ (tensorModule A X N).a) =
      ((α_ M.A A D).hom ≫ M.A ◁ dualActionMap N) ≫
        (tensorRightHomEquiv M.A D N.A X).symm g := by
  have he : N.a ▷ D ≫ ε_ D N.A = ((α_ N.A A D).hom ≫ N.A ◁ dualActionMap N) ≫ ε_ D N.A :=
    balanced_evaluation N
  rw [tensorModule_act]
  dsimp [tensorRightHomEquiv]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, he,
    whisker_exchange_assoc]
  monoidal

/-- Under the ambient adjunction the equalizer condition on a right-module
map is precisely the balancing condition of the coequalizer (7.16). -/
theorem balanced_iff_rightLinear {X : C} (g : M.A ⟶ X ⊗ N.A) :
    letI := dualAction N
    relativeTensor.Balanced M.action ((tensorRightHomEquiv M.A D N.A X).symm g) ↔
      g ▷ A ≫ (tensorModule A X N).a = M.a ≫ g := by
  let := dualAction N
  rw [← (tensorRightHomEquiv (M.A ⊗ A) D N.A X).symm.injective.eq_iff,
    uncurry_action, tensorRightHomEquiv_symm_naturality]
  exact eq_comm

variable [HasCoequalizers C]

/-- The relative tensor product `M ⊗_A *N` of (7.17). -/
def tensorDual : C :=
  letI := dualAction N
  relativeTensor M.action (N := D)

/-- The coequalizer map used in (7.17). -/
def tensorDualπ : M.A ⊗ D ⟶ tensorDual M N :=
  letI := dualAction N
  relativeTensor.π M.action

instance : Epi (tensorDualπ M N) := by
  let := dualAction N
  exact coequalizer.π_epi

/-- EGNO (7.17). Precompose with the coequalizer map and transpose. -/
def relativeTensorHomEquiv (X : C) :
    (tensorDual M N ⟶ X) ≃ (M ⟶ tensorModule A X N) := by
  letI := dualAction N
  refine (relativeTensor.homEquiv M.action (N := D) X).trans ?_
  let e := tensorRightHomEquiv M.A D N.A X
  exact {
    toFun := fun f => ⟨e f.val, (balanced_iff_rightLinear M N (e f.val)).mp (by
      rw [show (tensorRightHomEquiv M.A D N.A X).symm (e f.val) = f.val from
        e.symm_apply_apply _]
      exact f.property)⟩
    invFun := fun g => ⟨e.symm g.f, (balanced_iff_rightLinear M N g.f).mpr (hom_comm A g)⟩
    left_inv := fun f => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun g => Monad.Algebra.Hom.ext (e.apply_symm_apply _) }

theorem relativeTensorHomEquiv_apply {X : C} (f : tensorDual M N ⟶ X) :
    (relativeTensorHomEquiv M N X f).f =
      tensorRightHomEquiv M.A D N.A X (tensorDualπ M N ≫ f) := rfl

@[reassoc] theorem π_relativeTensorHomEquiv_symm {X : C} (g : M ⟶ tensorModule A X N) :
    tensorDualπ M N ≫ (relativeTensorHomEquiv M N X).symm g =
      (tensorRightHomEquiv M.A D N.A X).symm g.f := by
  have h := congrArg Monad.Algebra.Hom.f ((relativeTensorHomEquiv M N X).apply_symm_apply g)
  rw [relativeTensorHomEquiv_apply] at h
  exact (Equiv.eq_symm_apply _).mpr h

/-- The same isomorphism on Hom spaces over the base field. -/
def relativeTensorHomLinearEquiv (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) :
    (tensorDual M N ⟶ X) ≃ₗ[k] (M ⟶ tensorModule A X N) where
  toEquiv := relativeTensorHomEquiv M N X
  map_add' f g := by
    apply Monad.Algebra.Hom.ext
    change (relativeTensorHomEquiv M N X (f + g)).f =
      (relativeTensorHomEquiv M N X f).f + (relativeTensorHomEquiv M N X g).f
    simp [relativeTensorHomEquiv_apply, tensorRightHomEquiv]
  map_smul' r f := by
    apply Monad.Algebra.Hom.ext
    change (relativeTensorHomEquiv M N X (r • f)).f = r • (relativeTensorHomEquiv M N X f).f
    simp [relativeTensorHomEquiv_apply, tensorRightHomEquiv]

end CatLib.RightModules
