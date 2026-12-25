/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:06:43 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Interval


/-! # Generators of the bar algebra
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

/-- Insert a single factor with units elsewhere. -/
def slot (i : Fin n) : H →ₐ[k] power k H n := interval k H i.castSucc i.succ

/-- Adjoin a leading unit. -/
def shift (n : ℕ) : power k H n →ₐ[k] power k H (n+1) :=
  Algebra.TensorProduct.includeRight

variable {k H}

@[simp] theorem shift_apply (x : power k H n) : shift k H n x = pair 1 x := rfl

theorem slot_succ (i : Fin n) (a : H) :
    slot k H i.succ a = pair 1 (slot k H i a) := rfl

theorem slot_zero (a : H) :
    slot k H (0 : Fin (n+1)) a = pair a (1 : power k H n) := by
  let L := Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.ofId k (power k H n))
  have e (x : H ⊗[k] H) :
      Algebra.TensorProduct.map (AlgHom.id k H) (interval k H (0 : Fin (n+1)) 0) x =
        L ((counit (R := k)).lTensor H x) := by
    induction x using TensorProduct.inductionOn with
    | tmul u v =>
      rw [Algebra.TensorProduct.map_tmul, interval_zero]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  change interval k H 0 (0 : Fin (n+1)).succ a = _
  rw [interval_start, e, lTensor_counit_comul]
  change a ⊗ₜ[k] algebraMap k (power k H n) 1 = _
  rw [map_one]
  rfl

theorem pair_factor (a : H) (x : power k H n) :
    pair a x = slot k H (0 : Fin (n+1)) a * shift k H n x := by
  rw [slot_zero, shift_apply, pair_mul, mul_one, one_mul]

/-- The individual tensor factors determine any algebra map. -/
theorem slot_ext {A : Type*} [Semiring A] [Algebra k A] {s t : power k H n →ₐ[k] A}
    (e : ∀ (i : Fin n) (a : H), s (slot k H i a) = t (slot k H i a)) : s = t := by
  induction n with
  | zero =>
    apply AlgHom.ext
    intro x
    exact (s.commutes x).trans (t.commutes x).symm
  | succ n ih =>
    have h : s.comp (shift k H n) = t.comp (shift k H n) :=
      ih (fun i a => e i.succ a)
    apply AlgHom.ext
    intro x
    induction x using induction with
    | on_pair a y =>
      rw [pair_factor, map_mul, map_mul, e]
      exact congrArg (_ * ·) (DFunLike.congr_fun h y)
    | on_add x y hx hy => rw [map_add, map_add, hx, hy]

end CatLib.ModuleObjects.Diagonal.Bar
