/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:27:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Basic

/-! # Composing crossings in the two tensor variables -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
section
variable {U V W R Q D : C}

/-- Move one object past two test objects successively. -/
def seq (f : X ⊗ A ⟶ A ⊗ Y) (d : Y ⊗ B ⟶ B ⊗ Z) :
    X ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ Z :=
  (α_ _ _ _).inv ≫ f ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ d ≫ (α_ _ _ _).inv

/-- Move two objects past the same test object. -/
def stack (f : X ⊗ A ⟶ A ⊗ Y) (d : U ⊗ A ⟶ A ⊗ V) :
    (X ⊗ U) ⊗ A ⟶ A ⊗ (Y ⊗ V) :=
  (α_ _ _ _).hom ≫ X ◁ d ≫ (α_ _ _ _).inv ≫ f ▷ V ≫ (α_ _ _ _).hom

def trivial (A : C) : (𝟙_ C) ⊗ A ⟶ A ⊗ (𝟙_ C) := (λ_ A).hom ≫ (ρ_ A).inv

def empty (X : C) : X ⊗ (𝟙_ C) ⟶ (𝟙_ C) ⊗ X := (ρ_ X).hom ≫ (λ_ X).inv

theorem seq_post (f : X ⊗ A ⟶ A ⊗ Y) (d : Y ⊗ B ⟶ B ⊗ Z) (p : Z ⟶ W) :
    seq f d ≫ (A ⊗ B) ◁ p = seq f (d ≫ B ◁ p) := by unfold seq; monoidal

theorem seq_pre (f : X ⊗ A ⟶ A ⊗ Y) (d : Y ⊗ B ⟶ B ⊗ Z) (p : W ⟶ X) :
    p ▷ (A ⊗ B) ≫ seq f d = seq (p ▷ A ≫ f) d := by unfold seq; monoidal

theorem seq_slide (f : X ⊗ A ⟶ A ⊗ Y) (d : W ⊗ B ⟶ B ⊗ Z) (p : Y ⟶ W) :
    seq f (p ▷ B ≫ d) = seq (f ≫ A ◁ p) d := by unfold seq; monoidal

theorem seq_assoc (f : X ⊗ A ⟶ A ⊗ Y) (d : Y ⊗ B ⟶ B ⊗ Z)
    (e : Z ⊗ E ⟶ E ⊗ W) :
    X ◁ (α_ A B E).hom ≫ seq f (seq d e) = seq (seq f d) e ≫ (α_ A B E).hom ▷ W := by
  unfold seq
  monoidal

theorem stack_post (f : X ⊗ A ⟶ A ⊗ Y) (d : U ⊗ A ⟶ A ⊗ V) (p : Y ⟶ Z) (q : V ⟶ W) :
    stack f d ≫ A ◁ (p ⊗ₘ q) = stack (f ≫ A ◁ p) (d ≫ A ◁ q) := by
  unfold stack
  rw [tensorHom_def',whiskerLeft_comp]
  simp only [assoc]
  rw [← associator_naturality_right_assoc,← whisker_exchange_assoc f q]
  monoidal

theorem stack_pre (f : X ⊗ A ⟶ A ⊗ Y) (d : U ⊗ A ⟶ A ⊗ V) (p : Z ⟶ X) (q : W ⟶ U) :
    (p ⊗ₘ q) ▷ A ≫ stack f d = stack (p ▷ A ≫ f) (q ▷ A ≫ d) := by
  unfold stack
  rw [tensorHom_def',comp_whiskerRight,assoc,associator_naturality_left_assoc,
    ← whisker_exchange_assoc p d]
  monoidal

theorem stack_seq (f : X ⊗ A ⟶ A ⊗ Y) (d : Y ⊗ B ⟶ B ⊗ Z)
    (e : U ⊗ A ⟶ A ⊗ V) (p : V ⊗ B ⟶ B ⊗ W) :
    stack (seq f d) (seq e p) = seq (stack f e) (stack d p) := by
  let a : (X ⊗ U) ⊗ (A ⊗ B) ⟶ (X ⊗ A) ⊗ (V ⊗ B) :=
    (α_ _ _ _).inv ≫ (α_ X U A).hom ▷ B ≫ (X ◁ e) ▷ B ≫
      (α_ X A V).inv ▷ B ≫ (α_ _ _ _).hom
  let b : (A ⊗ Y) ⊗ (B ⊗ W) ⟶ (A ⊗ B) ⊗ (Z ⊗ W) :=
    (α_ _ _ _).hom ≫ A ◁ (α_ Y B W).inv ≫ A ◁ d ▷ W ≫
      A ◁ (α_ B Z W).hom ≫ (α_ _ _ _).inv
  calc
    _ = a ≫ (X ⊗ A) ◁ p ≫ f ▷ (B ⊗ W) ≫ b := by unfold seq stack a b; monoidal
    _ = _ := by rw [whisker_exchange_assoc]; unfold seq stack a b; monoidal

theorem stack_natural (f : X ⊗ A ⟶ A ⊗ Y) (d : U ⊗ A ⟶ A ⊗ V)
    (f' : X ⊗ B ⟶ B ⊗ Y) (d' : U ⊗ B ⟶ B ⊗ V) (p : A ⟶ B)
    (e : X ◁ p ≫ f' = f ≫ p ▷ Y) (t : U ◁ p ≫ d' = d ≫ p ▷ V) :
    (X ⊗ U) ◁ p ≫ stack f' d' = stack f d ≫ p ▷ (Y ⊗ V) := by
  unfold stack
  rw [associator_naturality_right_assoc,← whiskerLeft_comp_assoc,t,whiskerLeft_comp,
    assoc,associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,e,
    comp_whiskerRight,assoc,associator_naturality_left]
  simp only [assoc]
end

end CatLib.GradedCentralizer
