/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:51:02 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Read
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Natural cochains on right-associated tensors
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable {n : ℕ} {P R Q P' R' W : D}

/-- The letters followed by a final coefficient. -/
def chain (F : C ⥤ D) (Q : D) : {n : ℕ} → Word C n → D
  | 0, _ => Q
  | _+1, w => F.obj w.1 ⊗ chain F Q w.2

/-- Apply the same family with the associators and unitors made
explicit, using right-associated source and target. -/
def reassociate : {n : ℕ} → {P R : D} → Family F n P R Q →
    (w : Word C n) → (P ⊗ chain F (𝟙_ D) w ⟶ R ⊗ chain F Q w)
  | 0, P, _, t, w => (ρ_ P).hom ≫ t w
  | _+1, _, _, t, w => (α_ _ (F.obj w.1) _).inv ≫
      reassociate (atHead t w.1) w.2 ≫ (α_ _ (F.obj w.1) _).hom

theorem reassociate_succ (t : Family F (n+1) P R Q) (X : C) (w : Word C n) :
    reassociate t (X, w) = (α_ P (F.obj X) (chain F (𝟙_ D) w)).inv ≫
      reassociate (atHead t X) w ≫ (α_ R (F.obj X) (chain F Q w)).hom := rfl

theorem reassociate_prepend (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R')
    (t : Family F n P R Q) (w : Word C n) :
    reassociate (prepend W a b t) w =
      a ▷ chain F (𝟙_ D) w ≫ (α_ W P _).hom ≫ W ◁ reassociate t w ≫
        (α_ W R _).inv ≫ b ▷ chain F Q w := by
  induction n generalizing P P' R R' with
  | zero =>
    change (ρ_ P').hom ≫ a ≫ W ◁ t w ≫ (α_ W R Q).inv ≫ b ▷ Q =
      a ▷ (𝟙_ D) ≫ (α_ W P (𝟙_ D)).hom ≫ W ◁ ((ρ_ P).hom ≫ t w) ≫
        (α_ W R Q).inv ≫ b ▷ Q
    monoidal
  | succ n ih =>
    let S := F.obj w.1
    let V := chain F (𝟙_ D) w.2
    let B := chain F Q w.2
    change (α_ P' S V).inv ≫ reassociate
        (prepend W (a ▷ S ≫ (α_ W P S).hom) ((α_ W R S).inv ≫ b ▷ S)
          (atHead t w.1)) w.2 ≫ (α_ R' S B).hom =
      a ▷ (S ⊗ V) ≫ (α_ W P _).hom ≫
        W ◁ ((α_ P S V).inv ≫ reassociate (atHead t w.1) w.2 ≫ (α_ R S B).hom) ≫
        (α_ W R _).inv ≫ b ▷ (S ⊗ B)
    rw [ih]
    monoidal

/-- The conventional map from the initial coefficient and the letters
to the letters and the final coefficient. -/
def nested (t : Family F n P (𝟙_ D) Q) (w : Word C n) :
    P ⊗ chain F (𝟙_ D) w ⟶ chain F Q w :=
  reassociate t w ≫ (λ_ _).hom

theorem nested_expand (p : HopfDouble.Relative F)
    (t : Family F n (p P).obj (𝟙_ D) Q) (X : C) (w : Word C n) :
    nested (expandOne p P t) (X, w) =
      (α_ P (F.obj X) (chain F (𝟙_ D) w)).inv ≫
        (p P).part.app X ▷ chain F (𝟙_ D) w ≫ (α_ _ _ _).hom ≫ F.obj X ◁ nested t w := by
  unfold nested
  erw [reassociate_succ, expandOne_head, reassociate_prepend]
  change ((α_ _ _ _).inv ≫ (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ (α_ _ _ _).hom) ≫
    (λ_ (F.obj X ⊗ chain F Q w)).hom = _
  monoidal

variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

theorem nested_read_zero (f : source p 0 A ⟶ B) (w : Word C 0) :
    nested (read p 0 A B f) w = (ρ_ A.1).hom ≫ p.unit A.1 ≫ f.f := by
  change ((ρ_ A.1).hom ≫ p.unit A.1 ≫ f.f ≫ (λ_ B.1).inv) ≫ (λ_ B.1).hom = _
  simp only [assoc, Iso.inv_hom_id, comp_id]

theorem nested_read (f : source p (n+1) A ⟶ B) (X : C) (w : Word C n) :
    nested (read p (n+1) A B f) (X, w) =
      (α_ A.1 (F.obj X) (chain F (𝟙_ D) w)).inv ≫
        (p A.1).part.app X ▷ chain F (𝟙_ D) w ≫ (α_ _ _ _).hom ≫
          F.obj X ◁ nested (read p n ((comonad p).obj A) B f) w :=
  nested_expand p _ X w

end CatLib.DavydovYetter.Bar
