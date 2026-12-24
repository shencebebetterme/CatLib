/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:48:34 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Cobar
public import Mathlib.CategoryTheory.Monad.Basic

/-! # The counit faces of the augmented bar resolution

The order of the signs is that of Gainutdinov–Haferkamp–Schweigert,
Definition 2.9. The first summand of `d n X` applies the counit to
the copy of `G` next to `X`. Only a natural transformation to the
identity is needed for the differential.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (G : C ⥤ C)

/-- Iterate starting at the argument, so recursion exposes the innermost factor. -/
abbrev power (n : ℕ) : C ⥤ C := Nat.rec (𝟭 C) (fun _ T => G ⋙ T) n

abbrev term (n : ℕ) (X : C) := (power G n).obj X

theorem power_succ (n : ℕ) : power G (n + 1) = G ⋙ power G n := rfl

theorem term_succ (n : ℕ) (X : C) : term G (n + 1) X = term G n (G.obj X) := rfl

theorem map_succ (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (power G (n+1)).map f = (power G n).map (G.map f) := rfl

variable {G} (ε : G ⟶ 𝟭 C) [Preadditive C]

/-- Alternately remove one copy of `G`, starting at the coefficient. -/
def d : (n : ℕ) → (X : C) → (term G (n+1) X ⟶ term G n X)
  | 0, X => ε.app X
  | n+1, X =>
    (show term G (n+1) (G.obj X) ⟶ term G n (G.obj X) from
      (power G (n+1)).map (ε.app X)) - d n (G.obj X)

theorem d_zero (X : C) : d ε 0 X = ε.app X := rfl

theorem d_succ (n : ℕ) (X : C) :
    d ε (n+1) X =
    (show term G (n+1) (G.obj X) ⟶ term G n (G.obj X) from
      (power G (n+1)).map (ε.app X)) - d ε n (G.obj X) := rfl

@[reassoc] theorem natural (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (power G (n+1)).map f ≫ d ε n Y = d ε n X ≫ (power G n).map f := by
  induction n generalizing X Y with
  | zero => exact ε.naturality f
  | succ n ih =>
    rw [d_succ, d_succ, Preadditive.comp_sub, Preadditive.sub_comp,
      map_succ (n := n+1), ← CategoryTheory.Functor.map_comp, ε.naturality,
      CategoryTheory.Functor.map_comp, ih]
    rfl

/-- Adjacent counit faces cancel, including at the augmentation. -/
@[reassoc (attr := simp)] theorem d_comp_d (n : ℕ) (X : C) :
    d ε (n+1) X ≫ d ε n X = 0 := by
  induction n generalizing X with
  | zero =>
    rw [d_succ, Preadditive.sub_comp, sub_eq_zero]
    exact ε.naturality (ε.app X)
  | succ n ih =>
    rw [d_succ ε (n+1), Preadditive.sub_comp, natural, sub_eq_zero]
    conv_rhs => rhs; rw [d_succ]
    rw [Preadditive.comp_sub, ih, sub_zero]

end CatLib.Bar
