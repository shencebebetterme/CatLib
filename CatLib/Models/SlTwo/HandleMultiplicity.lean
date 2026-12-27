/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:12:12 +08:00
-/
module

public import CatLib.Models.SlTwo.PetalPaths

/-! # Handle recursion with paired labels
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Finset

@[simp] theorem handleMultiplicity_zero (k c : ℕ) :
    handleMultiplicity k 0 c = if c = 0 then 1 else 0 := by
  simp [handleMultiplicity,petalMultiplicity]

/-- Adding one handle applies the fusion matrix of each weight twice. -/
theorem handleMultiplicity_succ (k g : ℕ) (c : Weight k) :
    handleMultiplicity k (g+1) c =
      ∑ a : Weight k, ∑ e : Weight k, ∑ d : Weight k,
        fusion k a e c * fusion k a d e * handleMultiplicity k g d := by
  unfold handleMultiplicity
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (g+1) => Weight k)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.snocEquiv,Equiv.coe_fn_mk,petalMultiplicity,
    Fin.snoc_castSucc,Fin.snoc_last]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [sum_mul]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_sum, fusion_comm k a e,fusion_comm k a d]
  exact Finset.sum_congr rfl fun _ _ => by unfold fusion; ring

end CatLib.SlTwo
