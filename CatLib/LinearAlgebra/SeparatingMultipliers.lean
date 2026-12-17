/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:59:09 +08:00
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Module.Basic

/-! # Linear independence from separation of coefficients

Given a relation `∑ cᵢ • vᵢ = 0`, suppose one can multiply the coefficients
by functions that separate any two indices and still obtain a relation.
Subtracting a scalar multiple of the first relation eliminates one term.
This is the linear algebra argument behind independence of characters.
-/

@[expose] public section
namespace CatLib

/-- Separating diagonal multipliers on the relations of nonzero vectors
force the vectors to be linearly independent. -/
theorem linearIndependent_of_separating_multipliers {k I V : Type*}
    [Field k] [AddCommGroup V] [Module k V] (v : I → V) (nz : ∀ i, v i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∃ f : I → k, f i ≠ f j ∧
      ∀ (s : Finset I) (c : I → k), ∑ a ∈ s, c a • v a = 0 →
        ∑ a ∈ s, (c a * f a) • v a = 0) : LinearIndependent k v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c eq i hi
    by_cases e : ∀ j ∈ s, i = j
    · have hs : s = {i} := Finset.ext fun j => by
        rw [Finset.mem_singleton]
        exact ⟨fun hj => (e j hj).symm,fun h => h.symm ▸ hi⟩
      rw [hs,Finset.sum_singleton] at eq
      by_contra h
      apply nz i
      rw [← inv_smul_smul₀ h (v i),eq,smul_zero]
    push Not at e
    obtain ⟨j,hj,ne⟩ := e
    obtain ⟨f,diff,mult⟩ := sep i j ne
    let b (a : I) := c a * (f a - f j)
    have zero : ∑ a ∈ s, b a • v a = 0 := by
      simp only [b,mul_sub,sub_smul,Finset.sum_sub_distrib,mult s c eq,
        show ∀ a, (c a * f j) • v a = f j • (c a • v a) by
          intro a; rw [mul_comm,mul_smul],← Finset.smul_sum,eq,smul_zero,sub_zero]
    have small : ∑ a ∈ s.erase j, b a • v a = 0 := by
      rw [← Finset.add_sum_erase _ _ hj] at zero
      simpa [b] using zero
    have z := ih _ (Finset.erase_ssubset hj) b small i (Finset.mem_erase.mpr ⟨ne,hi⟩)
    exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr diff)

end CatLib
