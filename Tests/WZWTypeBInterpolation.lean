/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:53:35 +08:00
-/
import CatLib.Modular.WZW.TypeBKernelSpan
import CatLib.Modular.WZW.TypeBKernelShift
import CatLib.Modular.WZW.TypeBSpinInterpolation

open CatLib.WZW CatLib.WZW.TypeB

variable {n k : ℕ} (hn : 2 ≤ n)
local notation "T" => DynkinType.B n hn

example (a : Weight (T) k) (i j : Fin n) (h : i ≠ j) : y hn k a.val i ≠ y hn k a.val j :=
  (y_injective hn k a).ne h

example (a : Weight (T) k) (b : Fin n → ℕ) (j : Bool × Fin n)
    (h : (fun l => (b l : ℤ)) = a.degree + step j)
    (h₁ : j.2.val ≠ 0) :
    kernel hn k b (-1 / letter hn k a.val j.2) ≠ 0 := by
  rw [kernel_shift_iff hn k a b j.2 j h]
  exact ⟨rfl, fun e => h₁ ((y_shift_eq_iff hn k a b j h).mp e).1⟩

example (hk : 2 ≤ k) (R : Finset (Fin (n+1))) (f : Fin (n+1) → ℂ)
    (h : ∀ m < R.card, ∑ j ∈ R, f j * elementary hn k (exterior hn hk j.val).val m = 0) :
    ∀ j ∈ R, f j = 0 :=
  elementary_independent hn hk _ R le_rfl f h

example : missingCos (n := 2) le_rfl 2 0 = 0 :=
  missingCos_zero le_rfl rfl

example (i : Fin 3) (hi : i ≠ 0) : 0 < missingCos (n := 2) le_rfl 2 i :=
  missingCos_pos le_rfl le_rfl i (.inr hi)

example (hk : 2 ≤ k) (f : Fin (n+1) → ℂ)
    (he : ∀ m < n, ∑ j, f j * elementary hn k (exterior hn hk j.val).val m = 0)
    (hs : ∑ j, f j * (T).probeValue k (spin hn (show 1 ≤ k by omega)).integrableModule
      (exterior hn hk j.val).val = 0) : ∀ j, f j = 0 :=
  fun j => elementary_spin_independent hn hk n Finset.univ (by simp) (Finset.mem_univ 0)
    f he hs j (Finset.mem_univ j)

#print axioms y_injective
#print axioms kernel_shift_iff
#print axioms y_shift_eq_iff
#print axioms kernel_mem
#print axioms elementary_independent
#print axioms elementary_spin_independent
