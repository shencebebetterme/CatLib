/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:01:55 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Read
public import CatLib.TensorCategory.DavydovYetter.CoefficientMaps
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The universal property of the iterated centralizer

Natural families on words are in bijection with arbitrary ambient
morphisms out of the iterated coend. The definition curries the
dual factors in the universal dinatural transformation of FGS §4.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (n : ℕ) (A : RelativeCenter F) {Q : D}
local notation "G" => comonad p
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))
local notation "Z" => fun n A => CategoryTheory.Functor.obj ((T) n) A

/-- Apply a map after the universal family, starting with the innermost variable. -/
def expand : (n : ℕ) → (A : RelativeCenter F) →
    ((Z n A).1 ⟶ Q) → Family F n A.1 (𝟙_ D) Q
  | 0, _, f => fun _ => f ≫ (λ_ Q).inv
  | n+1, A, f => expandOne p A.1 (expand n ((G).obj A) f)

theorem expand_head (f : (Z (n+1) A).1 ⟶ Q) (X : C) :
    atHead (expand p (n+1) A f) X =
      prepend (F.obj X) ((p A.1).part.app X)
        ((ρ_ (F.obj X)).hom ≫ (λ_ (F.obj X)).inv) (expand p n ((G).obj A) f) := rfl

theorem expand_natural (f : (Z n A).1 ⟶ Q) : Natural (expand p n A f) := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih => exact (expandOne_natural_iff p A.1 _).mpr (ih ((G).obj A) f)

theorem expand_injective : Function.Injective (expand p n A (Q := Q)) := by
  induction n generalizing A with
  | zero =>
    intro f g h
    exact (cancel_mono (λ_ Q).inv).mp (congrFun h PUnit.unit)
  | succ n ih =>
    intro f g h
    exact ih ((G).obj A) ((expandOne_injective p A.1) h)

theorem expand_surjective {t : Family F n A.1 (𝟙_ D) Q} (ht : Natural t) :
    ∃ f : (Z n A).1 ⟶ Q, expand p n A f = t := by
  induction n generalizing A with
  | zero =>
    refine ⟨t PUnit.unit ≫ (λ_ Q).hom, ?_⟩
    funext w
    cases w
    change (t PUnit.unit ≫ (λ_ Q).hom) ≫ (λ_ Q).inv = t PUnit.unit
    rw [assoc, Iso.hom_inv_id, comp_id]
  | succ n ih =>
    obtain ⟨s, hs, rfl⟩ := expandOne_surjective p ht
    obtain ⟨f, rfl⟩ := ih ((G).obj A) hs
    exact ⟨f, rfl⟩

/-- This formulation includes the empty word and places no linearity
condition on either of the categories. -/
def iteratedCoendEquiv :
    ((Z n A).1 ⟶ Q) ≃ {t : Family F n A.1 (𝟙_ D) Q // Natural t} := by
  refine Equiv.ofBijective (fun f => ⟨expand p n A f, expand_natural p n A f⟩)
    ⟨fun _ _ h => expand_injective p n A (congrArg Subtype.val h), ?_⟩
  intro t
  obtain ⟨f, hf⟩ := expand_surjective p n A t.property
  exact ⟨f, Subtype.ext hf⟩

/-- Adjunction on the outermost bar factor in the recursive ordering. -/
def outer : (n : ℕ) → (A B : RelativeCenter F) →
    (source p n A ⟶ B) ≃ ((Z n A).1 ⟶ B.1)
  | 0, A, B => p.adjunction.homEquiv A.1 B
  | n+1, A, B => outer n ((G).obj A) B

/-- Reading an equivariant bar cochain first uses the free adjunction. -/
theorem read_eq_expand (B : RelativeCenter F) (f : source p n A ⟶ B) :
    read p n A B f = expand p n A (outer p n A B f) := by
  induction n generalizing A with
  | zero => funext w; exact (assoc (p.unit A.1) f.f (λ_ B.1).inv).symm
  | succ n ih => exact congrArg (expandOne p A.1) (ih ((G).obj A) f)

end CatLib.DavydovYetter.Bar
