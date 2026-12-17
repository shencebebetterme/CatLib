/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:21:53 +08:00
-/
import CatLib.Modular.WZW.TypeCKernelSpan
import CatLib.Modular.WZW.TypeCInterpolation

open CatLib.WZW CatLib.WZW.TypeC

variable {n k : ℕ} (hn : 2 ≤ n)

example (hk : 1 ≤ k) (R : Finset (Fin (n+1))) (f : Fin (n+1) → ℂ)
    (h : ∀ m < R.card, ∑ j ∈ R, f j * elementary hn k (exterior hn hk j.val).val m = 0) :
    ∀ j ∈ R, f j = 0 :=
  elementary_independent hn hk _ R le_rfl f h

example (z : ℂ) :
    (fun b => kernel hn k b z) ∈ Submodule.span ℂ
      (Set.range (fun m : Fin (n+1) => fun b => elementary hn k b m.val)) :=
  kernel_mem hn k z

#print axioms kernel_shift
#print axioms kernel_mem
#print axioms elementary_independent
