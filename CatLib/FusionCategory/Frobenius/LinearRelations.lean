/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:36:29 +08:00
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Descending linear relations through the fixed field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Scalars
variable {I C Γ M N : Type} [Field C] [AddCommGroup M] [Module C M]
    [AddCommGroup N] [Module C N]

def lin (x : I → M) (s : Finset I) (a : I → C) : M := ∑ i ∈ s, a i • x i

theorem lin_diff (x : I → M) (s : Finset I) (a b : I → C) (c : C) :
    lin x s (fun i => a i - c*b i) = lin x s a - c • lin x s b := by
  simp [lin,sub_smul,mul_smul,Finset.sum_sub_distrib,Finset.smul_sum]

theorem lin_mul (x : I → M) (s : Finset I) (a : I → C) (c : C) :
    lin x s (fun i => c*a i) = c • lin x s a := by
  simp [lin,mul_smul,Finset.smul_sum]

theorem erase (x : I → M) {s : Finset I} {a : I → C} {i : I}
    (hi : i ∈ s) (e : a i = 0) : lin x (s.erase i) a = lin x s a := by
  unfold lin
  rw [← Finset.add_sum_erase s (fun j => a j • x j) hi,e,zero_smul,zero_add]

/-- All linear relations on a finite set are consequences of the relations
with coefficients fixed by the given family of endomorphisms. -/
theorem descend (x : I → M) (y : I → N) (σ : Γ → (C →+* C))
    (stable : ∀ s a, lin x s a = 0 → ∀ g, lin x s (σ g ∘ a) = 0)
    (fixed : ∀ s a, (∀ i ∈ s, ∀ g, σ g (a i) = a i) → lin x s a = 0 → lin y s a = 0)
    (s : Finset I) (a : I → C) (e : lin x s a = 0) : lin y s a = 0 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    have short (b : I → C) (h : lin x s b = 0) (i) (hi : i ∈ s) (u : b i = 0) :
        lin y s b = 0 := by
      rw [← erase y hi u]
      exact ih _ (Finset.erase_ssubset hi) _ ((erase x hi u).trans h)
    by_cases dep : ∃ b : I → C, lin x s b = 0 ∧ (∃ i ∈ s, b i = 0) ∧ ∃ j ∈ s, b j ≠ 0
    · obtain ⟨b,h,⟨i,hi,t⟩,j,hj,u⟩ := dep
      let c := a j / b j
      have d := short (fun k => a k - c*b k)
        (by rw [lin_diff,e,h,smul_zero,sub_zero]) j hj (by simp [c,u])
      rwa [lin_diff,short b h i hi t,smul_zero,sub_zero] at d
    by_cases z : ∀ i ∈ s, a i = 0
    · exact Finset.sum_eq_zero fun i hi => by rw [z i hi,zero_smul]
    push Not at z
    obtain ⟨i,hi,u⟩ := z
    let b := fun j => (a i)⁻¹ * a j
    have h : lin x s b = 0 := by rw [show lin x s b = _ from lin_mul x s a _,e,smul_zero]
    have t : ∀ j ∈ s, ∀ g, σ g (b j) = b j := by
      intro j hj g
      by_contra ne
      refine dep ⟨fun k => (σ g ∘ b) k - 1*b k,?_,⟨i,hi,?_⟩,j,hj,?_⟩
      · rw [lin_diff,stable _ _ h g,h,smul_zero,sub_zero]
      · simp [b,u]
      · simpa [sub_ne_zero] using ne
    have q := fixed _ b t h
    unfold b at q
    rw [lin_mul] at q
    rw [← smul_inv_smul₀ u (lin y s a),q,smul_zero]

end Scalars

end CatLib.Frobenius.External.Companion.Specialization
