/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:23:52 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.MultilinearEvaluation
public import CatLib.FusionCategory.Rigidity.CobarFaces

/-!
# The internal and final faces of the cochain differential

After evaluation, a crossing past `FX` followed by peeling at `FY`
is evaluation at `F(X ⊗ Y)` transported along the tensorator. This
identifies the alternating sum `dₙ` with the faces that merge successive
variables and the final face crossing the right coefficient.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and
relative homological algebra*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Multilinear

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (B : RelativeCenter F) {n : ℕ} {P R : D}

local notation "T" => Cobar.term (step k F) B

/-- Crossing before evaluation merges two variables. The tensorators `μ`
and `δ` identify `FX ⊗ FY` with `F(X ⊗ Y)` on both sides. -/
theorem oneStep_cross (g : P ⟶ R ⊗ (T (n+1)).1) (X Y : C) :
    oneStep k F B (n := n) (g ▷ F.obj X ≫ cross F (T (n+1)) R X) Y =
      ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y) ≫
        oneStep k F B g (X ⊗ Y) ≫
          (R ◁ δ F X Y ≫ (α_ R (F.obj X) (F.obj Y)).inv) ▷ (T n).1 := by
  unfold oneStep
  erw [comp_whiskerRight, Category.assoc, peel_merge k F (T n),
    associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [Category.assoc]

variable [Preadditive D] [MonoidalPreadditive D]

local notation "d" => Cobar.d B (point k F)

/-- Evaluation preserves differences even without a linear structure on `D`. -/
theorem expand_sub (g h : P ⟶ R ⊗ (T n).1) :
    expand k F B (n := n) (g - h) = expand k F B g - expand k F B h := by
  induction n generalizing P R with
  | zero => rfl
  | succ n ih =>
    funext w
    have eq : oneStep k F B (g - h) w.1 = oneStep k F B g w.1 - oneStep k F B h w.1 := by
      have hw : (g - h) ▷ F.obj w.1 = g ▷ F.obj w.1 - h ▷ F.obj w.1 :=
        (tensorRight (F.obj w.1)).map_sub
      unfold oneStep
      rw [hw, Preadditive.sub_comp]
    exact congrFun ((congrArg (expand k F B (n := n)) eq).trans (ih _ _)) w.2

/-- The alternating sum on the `n` cobar factors evaluates to the usual
cochain faces after the first one, beginning with the sign `+`. -/
theorem expand_remaining (g : P ⟶ R ⊗ (T n).1) :
    expand k F B (n := n+1) (g ≫ R ◁ (d n).f) = remaining B (expand k F B g) := by
  induction n generalizing P R with
  | zero =>
    funext w
    change (g ≫ R ◁ (d 0).f) ▷ F.obj w.1 ≫ peel k F B R w.1 =
      g ▷ F.obj w.1 ≫ cross F B R w.1
    erw [comp_whiskerRight, Category.assoc, peel_d_zero k F B]
  | succ n ih =>
    funext w
    let X := w.1
    let Y := w.2.1
    have eq : oneStep k F B (n := n+1) (g ≫ R ◁ (d (n+1)).f) X =
        (g ▷ F.obj X ≫ cross F (T (n+1)) R X) -
          (oneStep k F B g X ≫ (R ⊗ F.obj X) ◁ (d n).f) := by
      unfold oneStep
      rw [comp_whiskerRight, Category.assoc, peel_d_succ k F B n,
        Preadditive.comp_sub, Category.assoc]
    have e := (congrArg (expand k F B (n := n+1)) eq).trans (expand_sub k F B _ _)
    have merge := (congrArg (expand k F B (n := n)) (oneStep_cross k F B g X Y)).trans
      (expand_change k F B _ _ _)
    exact (congrFun e w.2).trans (congrArg₂ Sub.sub (congrFun merge w.2.2)
      (congrFun (ih (oneStep k F B g X)) w.2))

end CatLib.DavydovYetter.Multilinear
