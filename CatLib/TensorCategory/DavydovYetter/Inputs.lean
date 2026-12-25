/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:40:34 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.MultilinearCochains
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The product category on words

Use the same tuples as in the multilinear complex. An arrow is a tuple
of maps and the functor sends it to the left-associated tensor of its
images, with an initial object as a parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}

/-- An object of the product of `n` copies of `C`. -/
structure Tuple (C : Type u) (n : ℕ) where
  letters : Word C n

/-- One morphism for each letter. -/
abbrev Maps : (n : ℕ) → Word C n → Word C n → Type v
  | 0, _, _ => PUnit
  | n+1, x, y => (x.1 ⟶ y.1) × Maps n x.2 y.2

def ids : (n : ℕ) → (x : Word C n) → Maps n x x
  | 0, _ => PUnit.unit
  | n+1, x => (𝟙 x.1, ids n x.2)

def join : (n : ℕ) → {x y z : Word C n} → Maps n x y → Maps n y z → Maps n x z
  | 0, _, _, _, _, _ => PUnit.unit
  | n+1, _, _, _, f, g => (f.1 ≫ g.1, join n f.2 g.2)

instance : Category.{v} (Tuple C n) where
  Hom x y := Maps n x.letters y.letters
  id x := ids n x.letters
  comp f g := join n f g
  id_comp := by
    rintro ⟨x⟩ ⟨y⟩ f
    induction n with
    | zero => rfl
    | succ n ih => exact Prod.ext (id_comp _) (ih x.2 y.2 f.2)
  comp_id := by
    rintro ⟨x⟩ ⟨y⟩ f
    induction n with
    | zero => rfl
    | succ n ih => exact Prod.ext (comp_id _) (ih x.2 y.2 f.2)
  assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨t⟩ f g h
    induction n with
    | zero => rfl
    | succ n ih => exact Prod.ext (assoc _ _ _) (ih x.2 y.2 z.2 t.2 f.2 g.2 h.2)

variable (F)

def act : {n : ℕ} → {x y : Word C n} → {P P' : D} →
    (P ⟶ P') → Maps n x y → (product F n P x ⟶ product F n P' y)
  | 0, _, _, _, _, a, _ => a
  | n+1, x, y, P, R, a, f => @act n x.2 y.2 (P ⊗ F.obj x.1) (R ⊗ F.obj y.1) (a ⊗ₘ F.map f.1) f.2

theorem act_ids (P : D) (x : Word C n) : act F (𝟙 P) (ids n x) = 𝟙 _ := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    simp only [ids, act, F.map_id, id_tensorHom, whiskerLeft_id, ih, product]

@[reassoc] theorem act_join {x y z : Word C n} (a : P ⟶ P') (b : P' ⟶ R)
    (f : Maps n x y) (g : Maps n y z) :
    act F a f ≫ act F b g = act F (a ≫ b) (join n f g) := by
  induction n generalizing P P' R with
  | zero => rfl
  | succ n ih =>
    simp only [act, join, ih, F.map_comp, tensorHom_comp_tensorHom]

/-- The prefix followed by the successive images of the letters. -/
def functor (n : ℕ) (P : D) : Tuple C n ⥤ D where
  obj x := product F n P x.letters
  map f := act F (𝟙 P) f
  map_id x := act_ids F P x.letters
  map_comp f g := by
    change act F (𝟙 P) (join n f g) = act F (𝟙 P) f ≫ act F (𝟙 P) g
    rw [act_join, id_comp]

end Inputs
end CatLib.DavydovYetter.Bar
