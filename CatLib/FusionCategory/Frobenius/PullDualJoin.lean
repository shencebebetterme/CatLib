/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:49:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PullCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The dual tensor comparison under transported presentations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C D : Type*} [Category* C] [Category* D] [FusionCategory k C]
    [MonoidalCategory D] {I S : Type} {L : I → C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame
variable (F : D ⥤ C) [F.Monoidal] {X Y Z U : D}
    (x : SumFrame L (F.obj X)) (y : SumFrame L (F.obj Y))
    (z : SumFrame L (F.obj Z)) (t : SumFrame L (F.obj U))
    {u : FusionTree I} (e : u.obj L ≅ 𝟙_ C)

variable (h : WordLattice p δ ar w a) (hw : IsNonarchimedean w)
    (c : Associators L a w) (b : Unitors u e a w)

include hw c b

theorem mapped_comparison [p₁ : ExactPairing X Y] [p₂ : ExactPairing X Z]
    (hy : Small F (product F y x) (neutral F e) h (ε_ X Y))
    (hz : Small F (neutral F e) (product F x z) h (η_ X Z)) :
    Small F y z h (rightDualIso p₁ p₂).hom := by
  simp only [rightDualIso,rightAdjointMate,id_whiskerRight,whiskerLeft_id,Category.id_comp]
  exact mapped_comp F _ _ _ h hw (mapped_right_inv F y e h b)
    (mapped_comp F _ _ _ h hw (mapped_left F y _ _ h hz)
      (mapped_comp F _ _ _ h hw (mapped_assoc_inv F y x z h c)
        (mapped_comp F _ _ _ h hw (mapped_right F _ _ z h hy) (mapped_left_unit F z e h b))))

variable [RightRigidCategory D] (r : ∀ i, Partner L i) (hc : DualBounds r e a w)
include hc

theorem mapped_tensor_eval :
    Small F (product F (product F (dualImage F r Y y) (dualImage F r X x)) (product F x y))
      (neutral F e) h (ε_ (X ⊗ Y) ((Yᘁ : D) ⊗ (Xᘁ : D))) := by
  have eq : ε_ (X ⊗ Y) ((Yᘁ : D) ⊗ (Xᘁ : D)) =
      (α_ (Yᘁ : D) (Xᘁ : D) (X ⊗ Y)).hom ≫
      (Yᘁ : D) ◁ (α_ (Xᘁ : D) X Y).inv ≫ (Yᘁ : D) ◁ (ε_ X (Xᘁ) ▷ Y) ≫
      (Yᘁ : D) ◁ (λ_ Y).hom ≫ ε_ Y (Yᘁ) := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  rw [eq]
  let y' := dualImage F r Y y
  let x' := dualImage F r X x
  exact mapped_comp F _ _ _ h hw (mapped_assoc F y' x' (product F x y) h c)
    (mapped_comp F _ _ _ h hw (mapped_left F y' _ _ h (mapped_assoc_inv F x' x y h c))
      (mapped_comp F _ _ _ h hw (mapped_left F y' _ _ h
        (mapped_right F _ _ y h (mapped_eval F x e h r hc)))
        (mapped_comp F _ _ _ h hw (mapped_left F y' _ _ h (mapped_left_unit F y e h b))
          (mapped_eval F y e h r hc))))

theorem mapped_dual_join :
    Small F (product F (dualImage F r Y y) (dualImage F r X x))
      (dualImage F r (X ⊗ Y) (product F x y)) h (rightDualTensorIso X Y).inv :=
  mapped_comparison F (product F x y) _ _ e h hw c b
    (mapped_tensor_eval F x y e h hw c b r hc) (mapped_cup F (product F x y) e h r hc)

end SumFrame
end CatLib.Frobenius.FusionTree
