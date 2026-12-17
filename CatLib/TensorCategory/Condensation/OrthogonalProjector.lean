/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:09:10 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.DaggerRetracts
public import CatLib.TensorCategory.Condensation.QuotientSection
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Orthogonal projections for the balanced tensor product

For compatible modules over a commutative normalized Q-system, the image
of the separability idempotent on `M ⊗ N` is `M ⊗_A N`. In a unitary
braiding the idempotent is self-adjoint. The same cup `μ†η` computes the
adjoints of the right action on `M` and the left action on `N`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

section Cup
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {A : C}
  (e : 𝟙_ C ⟶ A ⊗ A) (s : e ≫ (β_ A A).inv = e)
include s

/-- A braid-invariant cup `e : 𝟙 → A ⊗ A` can be inserted on either side
of `X`, sliding one of its legs past `X` with the braiding. -/
theorem slide_braided_cup (X : C) :
    (ρ_ X).inv ≫ X ◁ e ≫ (α_ X A A).inv ≫ (β_ A (X ⊗ A)).inv =
      (λ_ X).inv ≫ e ▷ X ≫ (α_ A A X).hom ≫ A ◁ (β_ A X).hom := by
  have w := braiding_naturality_left e X
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at w
  rw [braiding_tensor_right_inv]
  simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, s]
  apply (cancel_mono ((α_ A X A).inv ≫ (β_ A X).hom ▷ A ≫ (α_ X A A).hom)).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc] using
    (congrArg (fun f => (λ_ X).inv ≫ f) w).symm
end Cup

namespace IsNormalizedQSystem
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] {A : C} [MonObj A] (h : IsNormalizedQSystem A)

omit [UnitaryMonoidalCategory C] in
/-- On a dagger module, insert `μ†η` on the right and act on its first leg to obtain `ρ†`. -/
theorem dagger_action {M : RightModules A} (m : h.daggerModule M) :
    dagger M.a = (ρ_ M.A).inv ≫ M.A ◁ (η[A] ≫ dagger μ[A]) ≫ (α_ M.A A A).inv ≫ M.a ▷ A := by
  rw [show dagger M.a = _ from m]
  change ((_ ≫ _) ≫ (_ ≫ _) ≫ _) = _
  simp [Category.assoc]
  rfl

variable [BraidedCategory C] [IsCommMonObj A] (ub : ∀ X Y : C, IsUnitaryIso (β_ X Y))
include ub

omit [UnitaryMonoidalCategory C] in
/-- The induced left action has adjoint obtained by inserting `μ†η` on the left. -/
theorem dagger_leftAction {N : RightModules A} (n : h.daggerModule N) :
    dagger N.action.braidedLeftAction =
      (λ_ N.A).inv ≫ (η[A] ≫ dagger μ[A]) ▷ N.A ≫ (α_ A A N.A).hom ≫ A ◁ N.action.braidedLeftAction := by
  have comm := congrArg dagger (IsCommMonObj.mul_comm A)
  rw [DaggerCategory.dagger_comp, ub A A] at comm
  change dagger ((β_ A N.A).hom ≫ N.a) = _ ≫ _ ≫ _ ≫ A ◁ ((β_ A N.A).hom ≫ N.a)
  rw [DaggerCategory.dagger_comp, ub, h.dagger_action n]
  simp only [Category.assoc, braiding_inv_naturality_left, whiskerLeft_comp]
  have w := slide_braided_cup (η[A] ≫ dagger μ[A]) (by rw [Category.assoc, comm]) N.A
  change (ρ_ N.A).inv ≫ N.A ◁ η[A] ≫ N.A ◁ dagger μ[A] ≫ (α_ N.A A A).inv ≫
    (β_ A (N.A ⊗ A)).inv ≫ A ◁ N.a = _
  simpa only [Category.assoc, whiskerLeft_comp] using (w =≫ A ◁ N.a)

/-- The separability projector `p = (ρ_M† ⊗ 1); α; (1 ⊗ λ_N)` is self-adjoint. -/
theorem balancedProjector_selfAdjoint {M N : RightModules A} (m : h.daggerModule M) (n : h.daggerModule N) :
    let i := ((rightModuleSeparation _ h.frobenius h.special).freeRetract M).i
    dagger (RightModules.balancedProjector M N i) = RightModules.balancedProjector M N i := by
  let i := ((rightModuleSeparation _ h.frobenius h.special).freeRetract M).i
  have adj : i.f = dagger M.a := m.symm
  change dagger (i.f ▷ N.A ≫ (α_ M.A A N.A).hom ≫ M.A ◁ N.action.braidedLeftAction) = _
  simp only [DaggerCategory.dagger_comp, UnitaryMonoidalCategory.dagger_whiskerLeft,
    UnitaryMonoidalCategory.dagger_whiskerRight, show dagger (α_ M.A A N.A).hom = _ from
      UnitaryMonoidalCategory.associator_unitary _ _ _, adj, DaggerCategory.dagger_dagger]
  rw [h.dagger_leftAction ub n]
  change _ = i.f ▷ N.A ≫ (α_ _ _ _).hom ≫ M.A ◁ N.action.braidedLeftAction
  rw [adj, h.dagger_action m]
  let q := (ρ_ M.A).inv ▷ N.A ≫ (M.A ◁ (η[A] ≫ dagger μ[A])) ▷ N.A ≫
    (α_ M.A A A).inv ▷ N.A ≫ (α_ (M.A ⊗ A) A N.A).hom
  calc
    _ = q ≫ (M.A ⊗ A) ◁ N.action.braidedLeftAction ≫ M.a ▷ N.A := by dsimp only [q]; monoidal
    _ = q ≫ M.a ▷ (A ⊗ N.A) ≫ M.A ◁ N.action.braidedLeftAction := by rw [whisker_exchange]
    _ = _ := by dsimp only [q]; monoidal

end IsNormalizedQSystem
end CatLib
