/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:54:57 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Inclusion
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Power


/-! # The bialgebra bar construction and the iterated diagonal

Right-associate tensor products with a final copy of the ground ring. This
keeps all face formulas uniform, including the empty tensor product.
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

variable (k H)

/-- The algebra in degree n, with the ordinary tensor product multiplication. -/
def power : ℕ → AlgCat.{u} k
  | 0 => AlgCat.of k k
  | n+1 => AlgCat.of k (H ⊗[k] (power n))

/-- The iterated coproduct, beginning with the counit. -/
def diagonal : (n : ℕ) → H →ₐ[k] power k H n
  | 0 => Bialgebra.counitAlgHom k H
  | n+1 => (Algebra.TensorProduct.map (AlgHom.id k H) (diagonal n)).comp
      (Bialgebra.comulAlgHom k H)

variable {k H} {n : ℕ}

def pair (a : H) (p : power k H n) : power k H (n+1) := a ⊗ₜ[k] p

theorem pair_mul (a b : H) (p q : power k H n) :
    pair a p * pair b q = pair (a*b) (p*q) :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

@[simp] theorem pair_one : pair (1 : H) (1 : power k H n) = 1 := rfl

/-- Induction on the first bar factor. -/
@[elab_as_elim] theorem induction {P : power k H (n+1) → Prop} (x : power k H (n+1))
    (on_pair : ∀ a p, P (pair a p)) (on_add : ∀ a b, P a → P b → P (a+b)) : P x := by
  change H ⊗[k] power k H n at x
  induction x using TensorProduct.inductionOn with
  | tmul a p => exact on_pair a p
  | add a b ha hb => exact on_add a b ha hb

/-- Evaluation of the total interval for a tuple of module objects. -/
abbrev word (X : Fin n → ModuleObjects k H C) := (evaluated (𝟭 _) n).obj X

theorem word_succ (X : Fin (n+1) → ModuleObjects k H C) :
    word X = X 0 ⊗ word (fun i => X i.succ) := rfl

end CatLib.ModuleObjects.Diagonal.Bar
