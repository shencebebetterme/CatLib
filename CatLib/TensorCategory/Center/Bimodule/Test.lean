/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:12:01 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Evaluation
public import CatLib.TensorCategory.Center.EndHalfBraiding
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Recovering a central crossing from its free bimodule tests

The map on generators has source and target in the base category.
Naturality extends its defining equation to every generalized element
of every bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable (P : Center (Modules A)) {X Y : C} {M N : Modules A}

abbrev swap (M : Modules A) := (P.2.β M).hom.hom

instance (M : Modules A) : IsIso (swap P M) :=
  (Bimod.forget (Mon.mk A) (B := Mon.mk A)).map_isIso (P.2.β M).hom

@[reassoc] theorem swap_natural (f : M ⟶ N) :
    (P.1 ◁ f).hom ≫ swap P N = swap P M ≫ (f ▷ P.1).hom :=
  congrArg Bimod.Hom.hom (P.2.naturality f)

@[reassoc] theorem swap_unit :
    swap P (𝟙_ (Modules A)) ≫ (λ_ P.1).hom.hom = (ρ_ P.1).hom.hom := by
  change ((P.2.β (𝟙_ _)).hom ≫ (λ_ P.1).hom).hom = _
  rw [FusionCenter.halfBraiding_unit, assoc, Iso.inv_hom_id, comp_id]

@[reassoc] theorem swap_pair (M N : Modules A) :
    (α_ P.1 M N).hom.hom ≫ swap P (M ⊗ N) ≫ (α_ M N P.1).hom.hom =
      ((P.2.β M).hom ▷ N).hom ≫ (α_ M P.1 N).hom.hom ≫ (M ◁ (P.2.β N).hom).hom := by
  refine congrArg Bimod.Hom.hom (show (α_ _ _ _).hom ≫ (P.2.β (M ⊗ N)).hom ≫ (α_ _ _ _).hom =
    (P.2.β M).hom ▷ N ≫ (α_ M P.1 N).hom ≫ M ◁ (P.2.β N).hom from ?_)
  rw [P.2.monoidal]
  simp only [assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, comp_id]

/-- Cross a free bimodule and evaluate on its generators. -/
def test (X : C) : P.1.X ⊗ X ⟶ A ⊗ (X ⊗ P.1.X) :=
  P.1.X ◁ freeBimodUnit A X ≫ q P.1 (freeBimod A X) ≫ swap P (freeBimod A X) ≫
    inv (evaluate P.1 (freeBimodUnit A X))

/-- The test equation on an arbitrary element of a bimodule. -/
@[reassoc] theorem test_eval (f : X ⟶ N.X) :
    test P X ≫ evaluate P.1 f = P.1.X ◁ f ≫ q P.1 N ≫ swap P N := by
  let g := freeBimodLift A N f
  have h : freeBimodUnit A X ≫ g.hom = f := freeBimodUnit_lift A f
  have k : evaluate P.1 f = evaluate P.1 (freeBimodUnit A X) ≫ (g ▷ P.1).hom := by
    rw [evaluate_first, h]
  rw [test, k, assoc, assoc, assoc, IsIso.inv_hom_id_assoc,
    ← swap_natural, q_second_assoc, ← whiskerLeft_comp_assoc, h]

@[reassoc] theorem test_natural (f : X ⟶ Y) :
    P.1.X ◁ f ≫ test P Y = test P X ≫ A ◁ f ▷ P.1.X := by
  apply (cancel_mono (evaluate P.1 (freeBimodUnit A Y))).mp
  rw [assoc, test_eval, assoc, evaluate_pre, test_eval, whiskerLeft_comp, assoc]

/-- Equality of all free tests detects equality of half-braidings. -/
theorem test_ext {R : Modules A} (b d : HalfBraiding R)
    (h : ∀ X, test (A := A) ⟨R,b⟩ X = test (A := A) ⟨R,d⟩ X) (N : Modules A) :
    (b.β N).hom = (d.β N).hom := by
  apply Bimod.hom_ext
  apply (cancel_epi (q R N)).mp
  have e := congrArg (· ≫ evaluate R (𝟙 N.X)) (h N.X)
  erw [test_eval, test_eval, whiskerLeft_id, id_comp, id_comp] at e
  exact e

end CatLib.BimoduleCenter
