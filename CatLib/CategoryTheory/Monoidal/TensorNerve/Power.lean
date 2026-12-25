/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:07:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Tuples
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Actual tensor powers on tuples

Fold the tensor product to the left starting with the first image. Only the
zeroth power is defined as the constant functor at the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

variable (F : C ⥤ D) (n : ℕ)

/-- Accumulate one more image on the right. -/
def accumulate : D × (Fin (n+1) → C) ⥤ D × (Fin n → C) where
  obj X := (X.1 ⊗ F.obj (X.2 0), fun i => X.2 i.succ)
  map f := (f.1 ⊗ₘ F.map (f.2 0), fun i => f.2 i.succ)
  map_id _ := Prod.ext (by change 𝟙 _ ⊗ₘ F.map (𝟙 _) = 𝟙 _; rw [F.map_id, id_tensorHom_id]) rfl
  map_comp f g := Prod.ext (by
    change (f.1 ≫ g.1) ⊗ₘ F.map (f.2 0 ≫ g.2 0) =
      (f.1 ⊗ₘ F.map (f.2 0)) ≫ (g.1 ⊗ₘ F.map (g.2 0))
    rw [F.map_comp, tensorHom_comp_tensorHom]) rfl

/-- Left fold with an initial coefficient. -/
def fold : (n : ℕ) → D × (Fin n → C) ⥤ D
  | 0 => CategoryTheory.Prod.fst _ _
  | n+1 => accumulate F n ⋙ fold n

/-- Use the first letter as the initial coefficient. -/
abbrev start := (uncons C n).functor ⋙ F.prod (𝟭 (Fin n → C))

/-- The left-associated tensor power of a functor, with independent variables. -/
def power : (n : ℕ) → (Fin n → C) ⥤ D
  | 0 => (CategoryTheory.Functor.const _).obj (𝟙_ D)
  | n+1 => start F n ⋙ fold F n

omit [MonoidalCategory C] in
theorem power_one (X : Fin 1 → C) : (power F 1).obj X = F.obj (X 0) := rfl

omit [MonoidalCategory C] in
theorem power_two (X : Fin 2 → C) :
    (power F 2).obj X = F.obj (X 0) ⊗ F.obj (X 1) := rfl

omit [MonoidalCategory C] in
theorem power_three (X : Fin 3 → C) :
    (power F 3).obj X = (F.obj (X 0) ⊗ F.obj (X 1)) ⊗ F.obj (X 2) := rfl

/-- The total product on the canonical diagrams of tuples. -/
abbrev evaluated := (tuples C n).functor ⋙ total F (Fin (n+1))

/-- The total product with the coefficient outside. -/
abbrev withCoefficient := (CategoryTheory.Prod.fst D (Fin n → C)).prod'
  (CategoryTheory.Prod.snd D (Fin n → C) ⋙ evaluated F n) ⋙ tensor D

omit [MonoidalCategory D] in
theorem evaluated_succ (X : Fin (n+1) → C) :
    (evaluated F (n+1)).obj X =
      F.obj (X 0 ⊗ (evaluated (𝟭 C) n).obj (fun i => X i.succ)) := rfl

omit [MonoidalCategory D] in
theorem evaluated_succ_map {X Y : Fin (n+1) → C} (f : X ⟶ Y) :
    (evaluated F (n+1)).map f =
      F.map (f 0 ⊗ₘ (evaluated (𝟭 C) n).map (show (fun i => X (Fin.succ i)) ⟶
        (fun i => Y (Fin.succ i)) from fun i => f i.succ)) := rfl

end CatLib.TensorNerve
