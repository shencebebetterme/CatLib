/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:21:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Products
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Power


/-! # Unbalanced tensors and projection to the balanced word

Leave the terminal R in place. Its right multiplication will be the
last outer action, even for the empty word.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
open CatLib.TensorNerve
variable {n : ℕ}

abbrev tail (X : Fin (n+1) → Modules k R) := fun i : Fin n => X i.succ

abbrev tails {X Y : Fin (n+1) → Modules k R} (f : X ⟶ Y) : tail X ⟶ tail Y :=
  fun i => f i.succ

abbrev word (X : Fin n → Modules k R) := (evaluated (𝟭 _) n).obj X

abbrev wordMap {X Y : Fin n → Modules k R} (f : X ⟶ Y) : word X ⟶ word Y :=
  (evaluated (𝟭 _) n).map f

theorem word_succ (X : Fin (n+1) → Modules k R) : word X = X 0 ⊗ word (tail X) := rfl

theorem wordMap_succ {X Y : Fin (n+1) → Modules k R} (f : X ⟶ Y) :
    wordMap f = f 0 ⊗ₘ wordMap (tails f) := rfl

/-- The tensor over k before imposing the n balancing relations. -/
def raw : {n : ℕ} → (Fin n → Modules k R) → ModuleCat.{u} k
  | 0, _ => object k R
  | _+1, X => ModuleCat.of k ((X 0).X ⊗[k] raw (tail X))

/-- The canonical balancing quotient. -/
def π : {n : ℕ} → (X : Fin n → Modules k R) → raw X →ₗ[k] (word X).X
  | 0, _ => LinearMap.id
  | _+1, X => (project (X 0) (word (tail X))).comp ((π (tail X)).lTensor (X 0).X)

def prepend (X : Fin (n+1) → Modules k R)
    (m : (X 0).X) (t : raw (tail X)) : raw X := m ⊗ₜ[k] t

theorem π_prepend (X : Fin (n+1) → Modules k R) (m : (X 0).X) (t : raw (tail X)) :
    π X (prepend X m t) = pair (X 0) (word (tail X)) m (π (tail X) t) := rfl

@[elab_as_elim] theorem raw_induction {X : Fin (n+1) → Modules k R} {P : raw X → Prop}
    (t : raw X) (pure : ∀ m s, P (prepend X m s))
    (add : ∀ x y, P x → P y → P (x+y)) : P t := by
  change (X 0).X ⊗[k] raw (tail X) at t
  induction t using TensorProduct.inductionOn with
  | tmul m p => exact pure m p
  | add x y hx hy => exact add x y hx hy

theorem π_surjective (X : Fin n → Modules k R) : Function.Surjective (π X) := by
  induction n with
  | zero => exact fun x => ⟨x, rfl⟩
  | succ n ih =>
    exact (project_surjective (X 0) (word (tail X))).comp
      (LinearMap.lTensor_surjective _ (ih (tail X)))

/-- Tensor the underlying maps over k. -/
def rawMap : {n : ℕ} → {X Y : Fin n → Modules k R} → (X ⟶ Y) → raw X →ₗ[k] raw Y
  | 0, _, _, _ => LinearMap.id
  | _+1, _, _, f => TensorProduct.map (underlying (f 0)) (rawMap (tails f))

theorem rawMap_prepend {X Y : Fin (n+1) → Modules k R} (f : X ⟶ Y)
    (m : (X 0).X) (t : raw (tail X)) :
    rawMap f (prepend X m t) = prepend Y (underlying (f 0) m) (rawMap (tails f) t) := rfl

theorem underlying_id (M : Modules k R) (x : M.X) : underlying (𝟙 M) x = x := rfl

attribute [local irreducible] underlying

set_option backward.isDefEq.respectTransparency true in
theorem π_natural {X Y : Fin n → Modules k R} (f : X ⟶ Y) (t : raw X) :
    underlying (wordMap f) (π X t) = π Y (rawMap f t) := by
  induction n with
  | zero => exact underlying_id (𝟙_ (Modules k R)) (show R from t)
  | succ n ih =>
    induction t using raw_induction with
    | pure m s =>
      rw [rawMap_prepend, π_prepend, π_prepend, ← ih]
      exact map_pair (f 0) (wordMap (tails f)) m (π _ s)
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end CatLib.BimodulePowers
