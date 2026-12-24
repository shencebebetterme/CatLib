/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:59:02 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Expansion
public import CatLib.CategoryTheory.Homological.Bar.Resolution
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reading a bar cochain on a word of objects

The degree zero bijection is adjunction. Every positive degree is
obtained by separating off one more coend variable, starting at the
coefficient. This implements the inverse of the map Γ in equation
(47) of Faitg–Gainutdinov–Schweigert.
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

variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)

/-- The comonad on the relative center associated to the centralizer. -/
abbrev comonad := p.adjunction.toComonad

/-- The unreduced term `Gⁿ⁺¹ A`. -/
abbrev source (n : ℕ) (A : RelativeCenter F) :=
  CatLib.Bar.term (comonad p).toFunctor (n+1) A

/-- Evaluate the cochain at each variable, from left to right. -/
def read : (n : ℕ) → (A B : RelativeCenter F) → (source p n A ⟶ B) →
    Family F n A.1 (𝟙_ D) B.1
  | 0, A, B, f => fun _ => p.unit A.1 ≫ f.f ≫ (λ_ B.1).inv
  | n+1, A, B, f => expandOne p A.1 (read n ((comonad p).obj A) B f)

variable (n : ℕ) (A B : RelativeCenter F)

theorem read_zero (f : source p 0 A ⟶ B) (w : Word C 0) :
    read p 0 A B f w = p.unit A.1 ≫ f.f ≫ (λ_ B.1).inv := rfl

theorem read_succ (f : source p (n+1) A ⟶ B) :
    read p (n+1) A B f = expandOne p A.1 (read p n ((comonad p).obj A) B f) := rfl

theorem read_head (f : source p (n+1) A ⟶ B) (X : C) :
    atHead (read p (n+1) A B f) X =
      prepend (F.obj X) ((p A.1).part.app X) ((ρ_ (F.obj X)).hom ≫ (λ_ (F.obj X)).inv)
        (read p n ((comonad p).obj A) B f) := rfl

theorem read_natural (f : source p n A ⟶ B) : Natural (read p n A B f) := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    rw [read_succ, expandOne_natural_iff]
    exact ih _ _

theorem read_injective : Function.Injective (read p n A B) := by
  induction n generalizing A with
  | zero =>
    intro f g e
    apply (p.adjunction.homEquiv A.1 B).injective
    apply (cancel_mono (λ_ B.1).inv).mp
    have h := congrFun e PUnit.unit
    rw [read_zero, read_zero, ← assoc, ← assoc] at h
    exact h
  | succ n ih =>
    intro f g e
    rw [read_succ, read_succ] at e
    exact ih _ (expandOne_injective p A.1 e)

theorem read_surjective {t : Family F n A.1 (𝟙_ D) B.1} (h : Natural t) :
    ∃ f : source p n A ⟶ B, read p n A B f = t := by
  induction n generalizing A with
  | zero =>
    let a := p.adjunction.homEquiv A.1 B
    let u : A.1 ⟶ B.1 := t PUnit.unit ≫ (λ_ B.1).hom
    refine ⟨a.symm u, ?_⟩
    funext w
    rw [read_zero, ← assoc]
    change a (a.symm u) ≫ (λ_ B.1).inv = t PUnit.unit
    rw [Equiv.apply_symm_apply]
    unfold u
    erw [assoc, Iso.hom_inv_id, comp_id]
  | succ n ih =>
    obtain ⟨s, hs, rfl⟩ := expandOne_surjective p h
    obtain ⟨f, hf⟩ := ih ((comonad p).obj A) hs
    refine ⟨f, ?_⟩
    erw [read_succ, hf]

end CatLib.DavydovYetter.Bar
