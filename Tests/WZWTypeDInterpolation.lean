/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:41:17 +08:00
-/
import CatLib.Modular.WZW.TypeDKernelSpan
import CatLib.Modular.WZW.TypeDKernelShift
import CatLib.Modular.WZW.TypeDInterpolation

open CatLib.WZW CatLib.WZW.TypeD

variable {n k : ℕ} (hn : 4 ≤ n)
local notation "T" => DynkinType.D n hn

example (a : Weight (T) k) (i j : Fin n) (h : i ≠ j) : y hn k a.val i ≠ y hn k a.val j :=
  (y_injective hn k a).ne h

example (a : Weight (T) k) (b : Fin n → ℕ) (j : Bool × Fin n)
    (h : (fun l => (b l : ℤ)) = a.degree + step j)
    (h₁ : j.2.val ≠ 0) (h₂ : j.2.val+1 ≠ n) :
    kernel hn k b (-1 / letter hn k a.val j.2) ≠ 0 := by
  rw [kernel_shift_iff hn k a b j.2 j h]
  exact ⟨rfl,fun e => ((y_shift_eq_iff hn k a b j h).mp e).elim
    (fun g => h₂ g.1) (fun g => h₁ g.1)⟩

example (hk : 2 ≤ k) (R : Finset (Fin (n+1))) (f : Fin (n+1) → ℂ)
    (h : ∀ m < R.card, ∑ j ∈ R, f j * elementary hn k (exterior hn hk j.val).val m = 0) :
    ∀ j ∈ R, f j = 0 :=
  elementary_independent hn hk _ R le_rfl f h

#print axioms y_injective
#print axioms kernel_shift_iff
#print axioms y_shift_eq_iff
#print axioms kernel_mem
#print axioms elementary_independent
#print axioms elementary_opposite
