/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:50:18 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Differential

/-! # Isolating the outermost factor in an augmented bar resolution
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] {G : C ⥤ C}

/-- The same power, with the outermost factor displayed. -/
def outer (G : C ⥤ C) : (n : ℕ) → (X : C) → G.obj (term G n X) ≅ term G (n+1) X
  | 0, _ => Iso.refl _
  | n+1, X => outer G n (G.obj X)

@[reassoc]
theorem outer_natural (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    G.map ((power G n).map f) ≫ (outer G n Y).hom =
      (outer G n X).hom ≫ (power G (n+1)).map f := by
  induction n generalizing X Y with
  | zero => exact (comp_id _).trans (id_comp _).symm
  | succ n ih => exact ih (G.map f)

variable [Preadditive C] [G.Additive] (ε : G ⟶ 𝟭 C)

/-- Removing the outermost factor is the final face in the
coefficient-first convention. -/
theorem outer_d (n : ℕ) (X : C) :
    (outer G (n+1) X).hom ≫ d ε (n+1) X =
      G.map (d ε n X) ≫ (outer G n X).hom +
        (-1 : ℤ)^(n+1) • (show G.obj (term G (n+1) X) ⟶ term G (n+1) X from ε.app _) := by
  induction n generalizing X with
  | zero =>
    rw [d_succ, pow_one, neg_one_smul, ← sub_eq_add_neg]
    change 𝟙 _ ≫ _ = _
    rw [id_comp]
    exact congrArg (· - d ε 0 (G.obj X)) (comp_id (G.map (d ε 0 X))).symm
  | succ n ih =>
    erw [d_succ ε (n+1), Preadditive.comp_sub, ← outer_natural (n+1) (ε.app X), d_succ ε n, G.map_sub,
      Preadditive.sub_comp]
    change _ - ((outer G (n+1) (G.obj X)).hom ≫ d ε (n+1) (G.obj X)) = _
    rw [ih, pow_succ _ (n+1), mul_neg_one, neg_smul]
    rw [← sub_eq_add_neg, ← sub_sub]
    rfl

end CatLib.Bar
