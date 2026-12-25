/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:04:18 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Powers


/-! # Coproducts supported on an interval of the bar tensor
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
variable {l m n : ℕ}

variable (k H)

/-- Place an element on each component of the interval from i to j using
the coproduct. Only i ≤ j is used. At a point we apply the counit. -/
def interval : {n : ℕ} → Fin (n+1) → Fin (n+1) → H →ₐ[k] power k H n
  | 0, _, _ => Bialgebra.counitAlgHom k H
  | n+1, i, j => Fin.cases ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H))
      (fun q => Fin.cases
        ((Algebra.TensorProduct.map (AlgHom.id k H)
          (interval (n := n) 0 q)).comp (Bialgebra.comulAlgHom k H))
        (fun p => Algebra.TensorProduct.includeRight.comp (interval p q)) i) j

variable {k H}

theorem interval_zero (a : H) :
    interval k H (0 : Fin (n+1)) 0 a = algebraMap k _ (counit (R := k) a) := by
  cases n <;> rfl

theorem interval_succ (i j : Fin (n+1)) (a : H) :
    interval k H i.succ j.succ a = pair 1 (interval k H i j a) := rfl

theorem interval_start (j : Fin (n+1)) (a : H) :
    interval k H (0 : Fin (n+2)) j.succ a =
      (Algebra.TensorProduct.map (AlgHom.id k H) (interval k H 0 j) (comul (R := k) a) :
        H ⊗[k] power k H n) := rfl

theorem interval_self (i : Fin (n+1)) (a : H) :
    interval k H i i a = algebraMap k _ (counit (R := k) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact interval_zero a
    | succ i =>
      rw [interval_succ, ih]
      exact (Algebra.TensorProduct.includeRight (R := k) (A := H)
        (B := power k H n)).commutes _

theorem interval_total (a : H) :
    interval k H (⊥ : Fin (n+1)) ⊤ a = diagonal k H n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have e : interval k H (⊥ : Fin (n+1)) ⊤ = diagonal k H n := AlgHom.ext ih
    change Algebra.TensorProduct.map (AlgHom.id k H) (interval k H (⊥ : Fin (n+1)) ⊤)
      (comul (R := k) a) = _
    rw [e]
    rfl

end CatLib.ModuleObjects.Diagonal.Bar
