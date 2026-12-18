/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:16:38 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DoubleCosetStabilizer
public import CatLib.GroupTheory.IndicatorConjugation

/-! # Reducing a conjugation-invariant sum on a double coset -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open GroupTheoreticalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) (f : G → ℂ)

private theorem restrict_sum (K : Subgroup G) (u : G → ℂ) :
    (∑ z : G, if z ∈ K then u z else 0) = ∑ z : K, u z.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ K)]
  simp
  exact Finset.sum_eq_zero fun i _ => ite_eq_right i.property

private theorem coset_row (y : H)
    (inv : ∀ (a : G) (x : H), f (rightConjugation x.val a) = f a) :
    (∑ b : G, if g⁻¹*y.val*b ∈ H then f b else 0) = ∑ x : H, f (g*x.val) := by
  rw [← (Equiv.mulLeft (g⁻¹*y.val)).symm.sum_comp]
  simp only [Equiv.mulLeft_symm_apply, mul_inv_rev, inv_inv,
    ← mul_assoc, mul_inv_cancel_right, inv_mul_cancel, one_mul]
  rw [restrict_sum]
  refine Fintype.sum_equiv (Equiv.mulRight y⁻¹) _ _ fun x => ?_
  change _ = f (g * (x.val * y.val⁻¹))
  rw [← inv (g * (x.val * y.val⁻¹)) y]
  simp [rightConjugation,mul_assoc]

private theorem coset_col (b : G)
    (supp : f b ≠ 0 → DoubleCoset.mk H H g = DoubleCoset.mk H H b) :
    (∑ y : H, if g⁻¹*y.val*b ∈ H then f b else 0) =
      (Fintype.card (stabilizerAt H g) : ℂ) * f b := by
  by_cases e : f b = 0
  · simp [e]
  obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.eq.mp (supp e)
  let w : H := ⟨u,hu⟩
  rw [← Equiv.sum_comp (Equiv.mulRight w⁻¹)]
  have p (y : H) : g⁻¹*((Equiv.mulRight w⁻¹ y : H) : G)*(u*g*v) ∈ H ↔
      y ∈ stabilizerAt H g := by
    change g⁻¹*(y.val*u⁻¹)*(u*g*v) ∈ H ↔ g⁻¹*y.val*g ∈ H
    rw [show g⁻¹*(y.val*u⁻¹)*(u*g*v) = g⁻¹*y.val*g*v by group]
    exact H.mul_mem_cancel_right hv
  simp_rw [p]
  rw [restrict_sum (stabilizerAt H g) (fun _ => f (u*g*v))]
  simp

theorem coset_average (inv : ∀ (a : G) (x : H), f (rightConjugation x.val a) = f a)
    (supp : ∀ b, f b ≠ 0 → DoubleCoset.mk H H g = DoubleCoset.mk H H b) :
    (∑ b, f b) / Fintype.card H = (∑ x : H, f (g*x.val)) / Fintype.card (stabilizerAt H g) := by
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero),mul_comm,mul_comm _ (Fintype.card H : ℂ),
    Finset.mul_sum]
  simp_rw [← coset_col H g f _ (supp _)]
  rw [Finset.sum_comm]
  simp_rw [coset_row H g f _ inv]
  simp

end CatLib.GroupIndicator
