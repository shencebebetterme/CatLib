/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:43:24 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.DrinfeldComparison

/-! # Evaluation of algebraic ribbon diagrams with coupons -/

@[expose] public section
noncomputable section
namespace CatLib.RibbonDiagram
open CategoryTheory MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
/-- Algebraic diagrams have typed boundary tensors and arbitrary coupons. -/
inductive Expr (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] :
    C → C → Type (max u v) where
  | id (A : C) : Expr C A A
  | coupon {A B : C} (f : A ⟶ B) : Expr C A B
  | stack {A B D : C} : Expr C A B → Expr C B D → Expr C A D
  | beside {A B D E : C} : Expr C A B → Expr C D E → Expr C (A ⊗ D) (B ⊗ E)
  | over (A B : C) : Expr C (A ⊗ B) (B ⊗ A)
  | under (A B : C) : Expr C (B ⊗ A) (A ⊗ B)
  | cup (A : C) : Expr C (𝟙_ C) (A ⊗ (Aᘁ : C))
  | cap (A : C) : Expr C ((Aᘁ : C) ⊗ A) (𝟙_ C)
  | twist (A : C) : Expr C A A
  | reverse {A B : C} : Expr C A B → Expr C (Bᘁ : C) (Aᘁ : C)
variable (r : RibbonStructure C)
def eval {A B : C} : Expr C A B → (A ⟶ B)
  | .id _ => 𝟙 _
  | .coupon f => f
  | .stack d e => eval d ≫ eval e
  | .beside d e => eval d ⊗ₘ eval e
  | .over X Y => (β_ X Y).hom
  | .under X Y => (β_ X Y).inv
  | .cup X => η_ X (Xᘁ : C)
  | .cap X => ε_ X (Xᘁ : C)
  | .twist X => r.θ.hom.app X
  | .reverse d => rightAdjointMate (eval d)
open Expr
def braidThreeLeft (X Y Z : C) : Expr C (X ⊗ (Y ⊗ Z)) (Z ⊗ (Y ⊗ X)) :=
  stack (coupon (α_ X Y Z).inv) (stack (beside (over X Y) (id Z))
    (stack (coupon (α_ Y X Z).hom) (stack (beside (id Y) (over X Z))
    (stack (coupon (α_ Y Z X).inv) (stack (beside (over Y Z) (id X)) (coupon (α_ Z Y X).hom))))))
def braidThreeRight (X Y Z : C) : Expr C (X ⊗ (Y ⊗ Z)) (Z ⊗ (Y ⊗ X)) :=
  stack (beside (id X) (over Y Z)) (stack (coupon (α_ X Z Y).inv)
    (stack (beside (over X Z) (id Y)) (stack (coupon (α_ Z X Y).hom) (beside (id Z) (over X Y)))))
/-- Local ribbon moves on algebraic expressions, closed under stacking,
juxtaposition and reversal. These relations do not use semantic equality. -/
inductive Move : {A B : C} → Expr C A B → Expr C A B → Prop where
  | idLeft {A B} (f : Expr C A B) : Move (stack (id A) f) f
  | idRight {A B} (f : Expr C A B) : Move (stack f (id B)) f
  | assoc {A B D E} (f : Expr C A B) (g : Expr C B D) (h : Expr C D E) :
      Move (stack (stack f g) h) (stack f (stack g h))
  | interchange {A B D E F G} (f : Expr C A B) (g : Expr C B D) (h : Expr C E F) (k : Expr C F G) :
      Move (stack (beside f h) (beside g k)) (beside (stack f g) (stack h k))
  | cancelOver (A B : C) : Move (stack (over A B) (under A B)) (id (A ⊗ B))
  | cancelUnder (A B : C) : Move (stack (under A B) (over A B)) (id (B ⊗ A))
  | slide {A B D E} (f : Expr C A B) (g : Expr C D E) :
      Move (stack (beside f g) (over B E)) (stack (over A D) (beside g f))
  | snake (A : C) : Move
      (stack (beside (cup A) (id A)) (stack (coupon (α_ A (Aᘁ : C) A).hom) (beside (id A) (cap A))))
      (coupon ((λ_ A).hom ≫ (ρ_ A).inv))
  | dualSnake (A : C) : Move
      (stack (beside (id (Aᘁ : C)) (cup A)) (stack (coupon (α_ (Aᘁ : C) A (Aᘁ : C)).inv)
        (beside (cap A) (id (Aᘁ : C)))))
      (coupon ((ρ_ (Aᘁ : C)).hom ≫ (λ_ (Aᘁ : C)).inv))
  | braid (X Y Z : C) : Move (braidThreeLeft X Y Z) (braidThreeRight X Y Z)
  | twistTensor (A B : C) : Move (twist (A ⊗ B))
      (stack (stack (over A B) (over B A)) (beside (twist A) (twist B)))
  | reverseTwist (A : C) : Move (reverse (twist A)) (twist (Aᘁ : C))
  | reverseStack {A B D} (f : Expr C A B) (g : Expr C B D) :
      Move (reverse (stack f g)) (stack (reverse g) (reverse f))
  | turnCup {A B} (f : Expr C A B) :
      Move (stack (cup B) (beside (id B) (reverse f))) (stack (cup A) (beside f (id (Aᘁ : C))))
  | turnCap {A B} (f : Expr C A B) :
      Move (stack (beside (reverse f) (id A)) (cap A)) (stack (beside (id (Bᘁ : C)) f) (cap B))
  | before {A B D} {f g : Expr C A B} (h : Move f g) (z : Expr C B D) : Move (stack f z) (stack g z)
  | after {A B D} (z : Expr C A B) {f g : Expr C B D} (h : Move f g) : Move (stack z f) (stack z g)
  | left {A B D E} {f g : Expr C A B} (h : Move f g) (z : Expr C D E) : Move (beside f z) (beside g z)
  | right {A B D E} (z : Expr C A B) {f g : Expr C D E} (h : Move f g) : Move (beside z f) (beside z g)
  | turn {A B} {f g : Expr C A B} (h : Move f g) : Move (reverse f) (reverse g)
theorem eval_move {A B : C} {f g : Expr C A B} (h : Move f g) : eval r f = eval r g := by
  induction h with
  | idLeft => simp [eval]
  | idRight => simp [eval]
  | assoc => simp [eval,Category.assoc]
  | interchange => simp [eval]
  | cancelOver => simp [eval]
  | cancelUnder => simp [eval]
  | slide => exact BraidedCategory.braiding_naturality _ _
  | snake _ => simp [eval]
  | dualSnake _ => simp [eval]
  | braid X Y Z => simpa [braidThreeLeft,braidThreeRight,eval] using BraidedCategory.yang_baxter X Y Z
  | twistTensor A B => exact r.tensor A B
  | reverseTwist A => exact r.ribbon A
  | reverseStack f g => exact comp_rightAdjointMate
  | turnCup f => simpa [eval] using coevaluation_comp_rightAdjointMate (eval r f)
  | turnCap f => simpa [eval] using rightAdjointMate_comp_evaluation (eval r f)
  | before _ _ ih | after _ _ ih | left _ _ ih | right _ _ ih | turn _ ih => simp [eval,ih]
/-- Category of the algebraic diagrams modulo the specified local moves. -/
structure Boundary (C : Type u) where
  label : C
instance : Category (Boundary C) where
  Hom a b := Quot (@Move C _ _ _ a.label b.label)
  id a := Quot.mk _ (Expr.id a.label)
  comp f g := Quot.liftOn f (fun x ↦ Quot.liftOn g (fun y ↦ Quot.mk _ (stack x y))
    (fun a b h ↦ Quot.sound (Move.after x h))) (by
      intro a b h
      induction g using Quot.ind with
      | _ z => exact Quot.sound (Move.before h z))
  id_comp := by intro A B f; induction f using Quot.ind; exact Quot.sound (Move.idLeft _)
  comp_id := by intro A B f; induction f using Quot.ind; exact Quot.sound (Move.idRight _)
  assoc := by
    intro A B D E f g h
    induction f using Quot.ind
    induction g using Quot.ind
    induction h using Quot.ind
    exact Quot.sound (Move.assoc _ _ _)
/-- Evaluation on the algebraic ribbon diagrams, well-defined under the local moves. -/
def evaluation : Boundary C ⥤ C where
  obj x := x.label
  map f := Quot.liftOn f (eval r) (fun _ _ h ↦ eval_move r h)
  map_comp := by intro A B D f g; induction f using Quot.ind; induction g using Quot.ind; rfl
end CatLib.RibbonDiagram
