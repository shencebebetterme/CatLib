/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:55:21 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Powers


/-! # Independent actions on the letters of a tuple
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Each tensor factor of H acts on the corresponding letter. -/
def action : {n : ℕ} → (X : Fin n → ModuleObjects k H C) →
    power k H n →ₐ[k] End (word X).obj
  | 0, _ => (base k C).ρ
  | n+1, X => (external (X 0)
      (show ModuleObjects k (power k H n) C from
        ⟨_, action (fun i => X i.succ)⟩)).ρ

variable {n : ℕ}

@[simp] theorem action_pair (X : Fin (n+1) → ModuleObjects k H C)
    (a : H) (p : power k H n) :
    (action X (pair a p)).asHom =
      ((X 0).ρ a).asHom ⊗ₘ (action (fun i => X i.succ) p).asHom :=
  external_tmul (X 0) ⟨_,action (fun i => X i.succ)⟩ a p

theorem action_diagonal (X : Fin n → ModuleObjects k H C) (a : H) :
    action X (diagonal k H n a) = (word X).ρ a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    let Y : Fin n → ModuleObjects k H C := fun i => X i.succ
    let T : ModuleObjects k (power k H n) C := ⟨_,action Y⟩
    have eq : (action Y).comp (diagonal k H n) = (word Y).ρ := AlgHom.ext (ih Y)
    apply End.ext
    change ((external (X 0) T).ρ ((diagonal k H n).toLinearMap.lTensor H
      (comul (R := k) a))).asHom = ((external (X 0) (word Y)).ρ (comul (R := k) a)).asHom
    rw [← external_right]
    exact congrArg (fun t => show (X 0).obj ⊗ (word Y).obj ⟶ (X 0).obj ⊗ (word Y).obj from
      ((external (X 0)
      (⟨(word Y).obj, t⟩ : ModuleObjects k H C)).ρ (comul (R := k) a)).asHom) eq

/-- A tuple morphism intertwines the separate actions. -/
theorem action_natural {X Y : Fin n → ModuleObjects k H C} (f : X ⟶ Y) (x : power k H n) :
    (action X x).asHom ≫ (evaluated (forget k H C) n).map f =
      (evaluated (forget k H C) n).map f ≫ (action Y x).asHom := by
  induction n with
  | zero =>
    change _ ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ _
    rw [id_comp, comp_id]
    rfl
  | succ n ih =>
    let T (U : Fin (n+1) → ModuleObjects k H C) : ModuleObjects k (power k H n) C :=
      ⟨_,action (fun i => U i.succ)⟩
    let g : (fun i : Fin n => X i.succ) ⟶ (fun i => Y i.succ) := fun i => f i.succ
    let v : T X ⟶ T Y := ⟨(evaluated (forget k H C) n).map g, ih g⟩
    exact external_comm (f 0) v x

end CatLib.ModuleObjects.Diagonal.Bar
