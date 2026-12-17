/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:31:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The comparison with the reversed product of duals has integral lifts

Only the cups and evaluations for the chosen presentations enter.
The source need not use these presentations as its global duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E]
    {q : PivotalStructure D} {w : AbsoluteValue k ℝ≥0}
open scoped MonoidalCategory

namespace SourceMark

variable {F : D ⥤ E} [F.Monoidal] {X Y Z W : E}
    (n : SourceNorm q w)

structure Cups (d : DualOver (k := k) F) : Prop where
  cup : ∀ {X} (x : SourceMark F X), Good n (one F) (x.tensor (d x)) (η_ X (Xᘁ))
  eval : ∀ {X} (x : SourceMark F X), Good n ((d x).tensor x) (one F) (ε_ X (Xᘁ))

namespace Cups
variable {n} {d : DualOver (k := k) F} (h : Cups n d) (c : Coherent n)
    (x : SourceMark F X) (y : SourceMark F Y)

include c in
theorem compare {z : SourceMark F Z} [p₁ : ExactPairing X Y] [p₂ : ExactPairing X Z]
    (hy : Good n (y.tensor x) (one F) (ε_ X Y))
    (hz : Good n (one F) (x.tensor z) (η_ X Z)) :
    Good n y z (rightDualIso p₁ p₂).hom := by
  simp only [rightDualIso,rightAdjointMate,id_whiskerRight,whiskerLeft_id,Category.id_comp]
  exact comp n (c.right_inv y) (comp n (hz.left y) (comp n (c.assoc_inv y x z)
    (comp n (hy.right z) (c.left_hom z))))

include c h

theorem tensor_cup :
    Good n (one F) ((x.tensor y).tensor ((d y).tensor (d x)))
      (η_ (X ⊗ Y) ((Yᘁ : E) ⊗ (Xᘁ : E))) := by
  have e : η_ (X ⊗ Y) ((Yᘁ : E) ⊗ (Xᘁ : E)) =
      η_ X (Xᘁ) ≫ (ρ_ X).inv ▷ (Xᘁ : E) ≫ (X ◁ η_ Y (Yᘁ)) ▷ (Xᘁ : E) ≫
        (α_ X Y (Yᘁ : E)).inv ▷ (Xᘁ : E) ≫ (α_ (X ⊗ Y) (Yᘁ : E) (Xᘁ : E)).hom := by
    rw [ExactPairing.tensor_coevaluation]
    monoidal
  rw [e]
  exact comp n (h.cup x) (comp n ((c.right_inv x).right (d x))
    (comp n (((h.cup y).left x).right (d x))
      (comp n ((c.assoc_inv x y (d y)).right (d x)) (c.assoc_hom (x.tensor y) (d y) (d x)))))

theorem tensor_eval :
    Good n (((d y).tensor (d x)).tensor (x.tensor y)) (one F)
      (ε_ (X ⊗ Y) ((Yᘁ : E) ⊗ (Xᘁ : E))) := by
  have e : ε_ (X ⊗ Y) ((Yᘁ : E) ⊗ (Xᘁ : E)) =
      (α_ (Yᘁ : E) (Xᘁ : E) (X ⊗ Y)).hom ≫
      (Yᘁ : E) ◁ (α_ (Xᘁ : E) X Y).inv ≫ (Yᘁ : E) ◁ (ε_ X (Xᘁ) ▷ Y) ≫
      (Yᘁ : E) ◁ (λ_ Y).hom ≫ ε_ Y (Yᘁ) := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  rw [e]
  exact comp n (c.assoc_hom (d y) (d x) (x.tensor y))
    (comp n ((c.assoc_inv (d x) x y).left (d y))
      (comp n (((h.eval x).right y).left (d y)) (comp n ((c.left_hom y).left (d y)) (h.eval y))))

theorem pair :
    Good n (d (x.tensor y)) ((d y).tensor (d x)) (rightDualTensorIso X Y).hom ∧
    Good n ((d y).tensor (d x)) (d (x.tensor y)) (rightDualTensorIso X Y).inv :=
  ⟨compare c (x.tensor y) _ (h.eval (x.tensor y)) (h.tensor_cup c x y),
    compare c (x.tensor y) _ (h.tensor_eval c x y) (h.cup (x.tensor y))⟩

end Cups
end SourceMark
end CatLib.Frobenius
