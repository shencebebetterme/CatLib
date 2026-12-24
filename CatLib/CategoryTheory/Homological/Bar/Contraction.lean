/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:49:30 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Differential

/-! # Contracting the bar complex after applying a functor

For a free–forgetful adjunction this uses just the adjunction unit.
For a comonad the comultiplication gives the analogous splitting
after applying the comonad itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (G : C ⥤ C)

variable {G} {D : Type*} [Category* D] (ε : G ⟶ 𝟭 C) (U : C ⥤ D)

/-- A natural section after applying `U`. -/
structure Splitting where
  section_ : U ⟶ G ⋙ U
  retract (X : C) : section_.app X ≫ U.map (ε.app X) = 𝟙 (U.obj X)

namespace Splitting
variable {ε U} (s : Splitting ε U) [Preadditive D]

/-- The signed insertion in the outermost slot. -/
def h : (n : ℕ) → (X : C) → (U.obj (term G n X) ⟶ U.obj (term G (n+1) X))
  | 0, X => s.section_.app X
  | n+1, X => -h n (G.obj X)

theorem h_zero (X : C) : s.h 0 X = s.section_.app X := rfl

theorem h_succ (n : ℕ) (X : C) : s.h (n+1) X = -s.h n (G.obj X) := rfl

@[reassoc] theorem natural (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    s.h n X ≫ U.map ((power G (n+1)).map f) =
      U.map ((power G n).map f) ≫ s.h n Y := by
  induction n generalizing X Y with
  | zero => exact (s.section_.naturality f).symm
  | succ n ih =>
    rw [h_succ, h_succ, Preadditive.neg_comp, Preadditive.comp_neg, map_succ (n := n+1), ih]
    rfl

variable [Preadditive C] [U.Additive]

omit [U.Additive] in
@[reassoc] theorem start (X : C) : s.h 0 X ≫ U.map (d ε 0 X) = 𝟙 (U.obj X) :=
  s.retract X

/-- The entire augmented complex contracts in the target of `U`. -/
theorem contract (n : ℕ) (X : C) :
    s.h (n+1) X ≫ U.map (d ε (n+1) X) + U.map (d ε n X) ≫ s.h n X =
      𝟙 (U.obj (term G (n+1) X)) := by
  induction n generalizing X with
  | zero =>
    rw [h_succ, d_succ, U.map_sub, Preadditive.neg_comp, Preadditive.comp_sub,
      s.natural, s.start]
    rw [neg_sub]
    exact sub_add_cancel _ _
  | succ n ih =>
    rw [h_succ s (n+1), d_succ ε (n+1), U.map_sub, Preadditive.neg_comp,
      Preadditive.comp_sub, s.natural, neg_sub, d_succ ε n X, U.map_sub,
      Preadditive.sub_comp, sub_add_sub_cancel]
    rw [h_succ s n X, Preadditive.comp_neg, sub_neg_eq_add]
    exact ih (G.obj X)

end Splitting

end CatLib.Bar
