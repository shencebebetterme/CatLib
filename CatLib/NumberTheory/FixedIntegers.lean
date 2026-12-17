/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:10:52 +08:00
-/
module

public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.RingTheory.Trace.Basic

/-! # Integral complex numbers fixed by rational automorphisms -/

@[expose] public section
namespace CatLib
open IntermediateField Polynomial
open scoped IntermediateField

/-- An algebraic integer fixed by all automorphisms of ℂ over ℚ is an
ordinary integer. Each rational embedding contributes the same element
to the trace. -/
theorem integer_of_fixed_complex {z : ℂ} (int : IsIntegral ℤ z)
    (fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = z) : ∃ n : ℤ, (n:ℂ)=z := by
  classical
  let K := ℚ⟮z⟯
  let x : K := AdjoinSimple.gen ℚ z
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional (int.tower_top (A := ℚ))
  have zr : aeval x (minpoly ℤ z) = 0 := by
    apply (algebraMap K ℂ).injective
    rw [map_zero,← aeval_algebraMap_apply]
    exact minpoly.aeval ℤ z
  have same (f : K →ₐ[ℚ] ℂ) : f x=z := by
    have root : aeval (f x) (minpoly ℤ z)=0 := by
      change aeval ((f.restrictScalars ℤ) x) _ = 0
      rw [aeval_algHom_apply (f.restrictScalars ℤ),zr,map_zero]
    obtain ⟨σ,h⟩ := exists_complex_lift_of_minpoly_root int root
    exact h.symm.trans (fixed σ)
  let n := Fintype.card (K →ₐ[ℚ] ℂ)
  have np : n≠0 := Fintype.card_ne_zero
  let r := Algebra.trace ℚ K x / n
  have tr : algebraMap ℚ ℂ (Algebra.trace ℚ K x) = ∑ f : K →ₐ[ℚ] ℂ, f x := trace_eq_sum_embeddings ℂ
  simp only [same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at tr
  have re : (r:ℂ) = z := by
    dsimp only [r]
    push_cast
    apply (div_eq_iff (by exact_mod_cast np)).mpr
    simpa [n,mul_comm] using tr
  have ir : IsIntegral ℤ r := (isIntegral_algebraMap_iff (B := ℂ)).mp (by simpa [re] using (show IsIntegral ℤ (r:ℂ) from re.symm ▸ int))
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp ir
  refine ⟨m,Eq.trans ?_ re⟩
  exact_mod_cast (show (m:ℚ)=r from hm)

end CatLib
