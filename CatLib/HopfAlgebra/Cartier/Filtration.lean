/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:12:50 +08:00
-/
module

public import CatLib.HopfAlgebra.WeightSpace
public import CatLib.HopfAlgebra.EnvelopingInjection
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # Generalized weight filtrations and translation (EGNO 5.10.2)

The ideal vanishing at a grouplike lowers its filtration by one.
Multiplication on the right by a grouplike carries each filtration
to the corresponding translated filtration.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cartier

open WithConv Coalgebra Coradical finiteRational TensorProduct Primitive
attribute [local instance] Coradical.regularModule Coradical.regularTower
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "A" => WithConv (H →ₗ[k] k)
local notation "G" => GroupLike k H

/-- Stage n is annihilated by the n-th power of the ideal at g. -/
def AtLevel (g : G) (n : ℕ) (x : H) : Prop := ∀ a ∈ weightIdeal g ^ n, a • x = 0

theorem level_zero (g : G) (x : H) : AtLevel g 0 x ↔ x = 0 := by
  constructor
  · intro h
    simpa using h 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
  · rintro rfl a _
    exact smul_zero _

theorem level_succ (g : G) (n : ℕ) (x : H) :
    AtLevel g (n + 1) x ↔ ∀ a ∈ weightIdeal g, AtLevel g n (a • x) := by
  unfold AtLevel
  rw [Submodule.pow_succ]
  constructor
  · intro h a ha b hb
    rw [← mul_smul]
    exact h _ (Ideal.mul_mem_mul hb ha)
  · intro h z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro b hb a ha
      rw [mul_smul]
      exact h a ha b hb
    · intro a b ha hb
      rw [add_smul, ha, hb, add_zero]

theorem contract_mul_groupLike (a : A) (x : H) (g : G) :
    a • (x * g.val) = toConv (a.ofConv.comp (LinearMap.mulRight k g.val)) • x * g.val := by
  change contract H a.ofConv (comul (R := k) (x * g.val)) =
    contract H (a.ofConv.comp (LinearMap.mulRight k g.val)) (comul (R := k) x) * g.val
  rw [Bialgebra.comul_mul, g.isGroupLikeElem_val.comul_eq_tmul_self]
  generalize comul (R := k) x = u
  induction u with
  | tmul b c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, contract_tmul, contract_tmul, smul_mul_assoc]
    rfl
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]

theorem AtLevel.translate {g : G} {n : ℕ} {x : H} (hx : AtLevel g n x) (h : G) :
    AtLevel (g * h) n (x * h.val) := by
  induction n generalizing x with
  | zero => rw [level_zero] at hx ⊢; rw [hx, zero_mul]
  | succ n ih =>
    rw [level_succ] at hx ⊢
    intro a ha
    rw [contract_mul_groupLike]
    exact ih (hx _ ha)

variable [Coalgebra.IsCocomm k H]

theorem translate {g : G} {x : H} (hx : x ∈ weightSpace g) (h : G) :
    x * h.val ∈ weightSpace (g * h) := by
  obtain ⟨n, hn⟩ := (mem_weightSpace_smul g x).mp hx
  exact (mem_weightSpace_smul _ _).mpr ⟨n, AtLevel.translate hn h⟩

/-- All blocks are translates of the identity block. -/
theorem mem_weightSpace_iff (g : G) (x : H) :
    x ∈ weightSpace g ↔ x * (g⁻¹).val ∈ weightSpace (1 : G) := by
  constructor
  · intro hx
    simpa only [mul_inv_cancel] using translate hx g⁻¹
  · intro hx
    simpa only [one_mul, mul_assoc, ← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one,
      mul_one] using translate hx g

end CatLib.Cartier
