/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:04:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Functoriality

/-! # Tensoring crossings using the multiplication of a monad -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C}
local notation "F" => T.toFunctor
local notation "μ₀" => T.μ.app
local notation "η₀" => T.η.app
abbrev Pass (T : Monad C) (X Y : C) := Family (tensorLeft X) T.toFunctor Y
variable {X Y Z U V W : C}

def stack (p : Pass T X U) (q : Pass T Y V) : Pass T (X ⊗ Y) (U ⊗ V) where
  app A := (α_ X Y A).hom ≫ X ◁ q.app A ≫ (α_ X (T.obj A) V).inv ≫
    p.app (T.obj A) ▷ V ≫ (α_ _ U V).hom ≫ (μ₀) A ▷ (U ⊗ V)
  naturality A B f := by
    have h : Y ◁ f ≫ q.app B = q.app A ≫ T.map f ▷ V := q.naturality f
    have t : X ◁ T.map f ≫ p.app (T.obj B) = p.app (T.obj A) ≫ T.map (T.map f) ▷ U :=
      p.naturality _
    change (X ⊗ Y) ◁ f ≫ _ ≫ _ = (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _) ≫ T.map f ▷ _
    rw [associator_naturality_right_assoc,← whiskerLeft_comp_assoc,h,whiskerLeft_comp,assoc,
      associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,t,comp_whiskerRight,assoc]
    erw [associator_naturality_left_assoc,← comp_whiskerRight,T.μ.naturality,comp_whiskerRight]
    simp only [assoc]

variable (T) in
def emptyPass : Pass T (𝟙_ C) (𝟙_ C) where
  app A := (λ_ A).hom ≫ (η₀) A ≫ (ρ_ _).inv
  naturality A B f := by
    change (𝟙_ C) ◁ f ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ T.map f ▷ _
    rw [leftUnitor_naturality_assoc,T.unit_naturality_assoc,assoc,assoc,
      rightUnitor_inv_naturality]

@[reassoc]
theorem stack_natural {X' Y' U' V' : C} {p : Pass T X U} {q : Pass T Y V}
    {p' : Pass T X' U'} {q' : Pass T Y' V'}
    (f : X ⟶ X') (g : Y ⟶ Y') (a : U ⟶ U') (b : V ⟶ V')
    (h : ∀ A, f ▷ A ≫ p'.app A = p.app A ≫ T.obj A ◁ a)
    (t : ∀ A, g ▷ A ≫ q'.app A = q.app A ≫ T.obj A ◁ b) (A : C) :
    (f ⊗ₘ g) ▷ A ≫ (stack p' q').app A = (stack p q).app A ≫ T.obj A ◁ (a ⊗ₘ b) := by
  dsimp only [stack]
  simp only [tensorHom_def,comp_whiskerRight,assoc]
  erw [associator_naturality_middle_assoc,associator_naturality_left_assoc,
    ← whiskerLeft_comp_assoc,t,whiskerLeft_comp,assoc,← whisker_exchange_assoc,
    ← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,h,comp_whiskerRight,assoc]
  erw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,whisker_exchange_assoc,
    associator_naturality_right_assoc,associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,
    whisker_exchange]

theorem stack_post (p : Pass T X U) (q : Pass T Y V) {U' V' : C} (a : U ⟶ U') (b : V ⟶ V') :
    stack (p.post a) (q.post b) = (stack p q).post (a ⊗ₘ b) := by
  ext A
  have h := stack_natural (p := p) (q := q) (p' := p.post a) (q' := q.post b)
    (𝟙 X) (𝟙 Y) a b (fun _ => by simp) (fun _ => by simp) A
  simpa using h

theorem stack_left (p : Pass T X U) (A : C) :
    (stack (emptyPass T) p).app A ≫ T.obj A ◁ (λ_ U).hom =
      (λ_ X).hom ▷ A ≫ p.app A := by
  dsimp only [stack,emptyPass]
  calc
    _ = (λ_ X).hom ▷ A ≫ p.app A ≫ ((η₀) (T.obj A) ≫ (μ₀) A) ▷ U := by monoidal
    _ = _ := by simp

theorem stack_right (p : Pass T X U) (A : C) :
    (stack p (emptyPass T)).app A ≫ T.obj A ◁ (ρ_ U).hom =
      (ρ_ X).hom ▷ A ≫ p.app A := by
  have t : X ◁ (η₀) A ≫ p.app (T.obj A) = p.app A ≫ T.map ((η₀) A) ▷ U :=
    p.naturality _
  dsimp only [stack,emptyPass]
  calc
    _ = (ρ_ X).hom ▷ A ≫ X ◁ (η₀) A ≫ p.app (T.obj A) ≫ (μ₀) A ▷ U := by monoidal
    _ = _ := by rw [← assoc (X ◁ _),t,assoc,← comp_whiskerRight]; simp

set_option maxHeartbeats 800000 in
theorem stack_assoc (p : Pass T X U) (q : Pass T Y V) (r : Pass T Z W) (A : C) :
    (stack (stack p q) r).app A ≫ T.obj A ◁ (α_ U V W).hom =
      (α_ X Y Z).hom ▷ A ≫ (stack p (stack q r)).app A := by
  have t : X ◁ (μ₀) A ≫ p.app (T.obj A) =
      p.app (T.obj (T.obj A)) ≫ T.map ((μ₀) A) ▷ U := p.naturality _
  have m : p.app (T.obj (T.obj A)) ≫ (μ₀) (T.obj A) ▷ U ≫ (μ₀) A ▷ U =
      X ◁ (μ₀) A ≫ p.app (T.obj A) ≫ (μ₀) A ▷ U := by
    rw [← assoc (X ◁ _),t,assoc,← comp_whiskerRight,← comp_whiskerRight,T.assoc]
  let front : ((X ⊗ Y) ⊗ Z) ⊗ A ⟶ (X ⊗ T.obj (T.obj A)) ⊗ V ⊗ W :=
    (α_ _ _ _).hom ≫ (X ⊗ Y) ◁ r.app A ≫ (α_ _ _ _).inv ≫
      (α_ X Y _).hom ▷ W ≫ (X ◁ q.app (T.obj A)) ▷ W ≫
      (α_ X _ V).inv ▷ W ≫ (α_ _ _ _).hom
  calc
    _ = front ≫ (p.app (T.obj (T.obj A)) ≫ (μ₀) (T.obj A) ▷ U ≫ (μ₀) A ▷ U) ▷ (V ⊗ W) ≫
        (α_ _ _ _).hom := by
      dsimp only [front,stack]
      monoidal
    _ = _ := by rw [m]; dsimp only [front,stack]; monoidal

end Centralizer
end CatLib.HopfDouble
