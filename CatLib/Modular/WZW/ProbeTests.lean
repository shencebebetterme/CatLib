/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:06:58 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeIsolation

/-! # Linear tests on the possible highest-weight summands

A test has zero weighted sum. Linear combinations of tests isolate
a single coefficient if they vanish on the rest of the support.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open Finset
variable {I : Type} [Fintype I] (f : I → ℂ)

def tests : Submodule ℂ (I → ℂ) where
  carrier := {g | ∑ i, f i * g i = 0}
  zero_mem' := by simp
  add_mem' {g h} hg hh := by
    change ∑ i, f i * g i = 0 at hg
    change ∑ i, f i * h i = 0 at hh
    simp only [Set.mem_ofPred_eq,Pi.add_apply,mul_add,sum_add_distrib,hg,hh,add_zero]
  smul_mem' c g hg := by
    change ∑ i, f i * g i = 0 at hg
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm _ c, ← mul_sum,hg,mul_zero]

theorem tests_single {g : I → ℂ} (hg : g ∈ tests f) (x : I) (hx : f x ≠ 0)
    (h : ∀ y, f y ≠ 0 → g y ≠ 0 → y = x) : g x = 0 := by
  change ∑ i, f i * g i = 0 at hg
  rw [sum_eq_single_of_mem x (mem_univ _) (fun y _ hy =>
    by_contra fun ne => hy (h y (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)))] at hg
  exact (mul_eq_zero.mp hg).resolve_left hx

theorem tests_three {r : I → ℂ} (ho : (1 : I → ℂ) ∈ tests f)
    (hr : r ∈ tests f) (hi : (fun x => (r x)⁻¹) ∈ tests f)
    {u v : ℂ} (hu : u ≠ 1) (hv : v ≠ 1) (huv : u ≠ v)
    (hs : ∀ x, f x ≠ 0 → r x ≠ 0 ∧ (r x = 1 ∨ r x = u ∨ r x = v))
    (hinj : ∀ x y, f x ≠ 0 → f y ≠ 0 → r x = r y → x = y) (x : I) : f x = 0 := by
  by_contra hx
  obtain ⟨hne,hx'⟩ := hs x hx
  obtain ⟨a,b,ha,hb,he⟩ : ∃ a b : ℂ, r x ≠ a ∧ r x ≠ b ∧
      ∀ y, f y ≠ 0 → r y ≠ a → r y ≠ b → r y = r x := by
    rcases hx' with h|h|h
    · exact ⟨u,v,h ▸ hu.symm,h ▸ hv.symm,fun y hy h₁ h₂ =>
        ((hs y hy).2.resolve_right (not_or.mpr ⟨h₁,h₂⟩)).trans h.symm⟩
    · exact ⟨1,v,h ▸ hu,h ▸ huv,fun y hy h₁ h₂ =>
        (((hs y hy).2.resolve_left h₁).resolve_right h₂).trans h.symm⟩
    · exact ⟨1,u,h ▸ hv,h ▸ huv.symm,fun y hy h₁ h₂ =>
        (((hs y hy).2.resolve_left h₁).resolve_left h₂).trans h.symm⟩
  let g (y : I) := r y - (a+b) + a*b*(r y)⁻¹
  have hg : g ∈ tests f := by
    simpa only [Pi.add_def, Pi.sub_def, Pi.smul_def, smul_eq_mul, Pi.one_def, mul_one,g]
      using (tests f).add_mem ((tests f).sub_mem hr ((tests f).smul_mem (a+b) ho))
        ((tests f).smul_mem (a*b) hi)
  have eq (y : I) (hy : f y ≠ 0) : g y * r y = (r y - a)*(r y - b) := by
    dsimp only [g]
    rw [add_mul,mul_assoc (a*b), inv_mul_cancel₀ (hs y hy).1]
    ring
  have h := tests_single f hg x hx (fun y hy ng => by
    have hn := mul_ne_zero ng (hs y hy).1
    rw [eq y hy] at hn
    exact hinj y x hy hx (he y hy (sub_ne_zero.mp (left_ne_zero_of_mul hn))
      (sub_ne_zero.mp (right_ne_zero_of_mul hn))))
  exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
    ((eq x hx).symm.trans (by rw [h,zero_mul]))

end CatLib.WZW
