/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:47:32 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GaloisTrace
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # Prime-power traces modulo the rational prime -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open Finset
open scoped Classical

private theorem frobenius_dvd {O : Type*} [CommRing O] {ι : Type*} [Fintype ι]
    (r : ι → ℤ) (d : ι → ℕ) {l : ℕ} (prime : l.Prime) (k : ℕ)
    (a : ∀ i, Fin (d i) → O) (roots : ∀ i j, a i j ^ (l ^ k) = 1) :
    (l : O) ∣ (∑ i, (r i : O) * ∑ j, a i j) ^ (l ^ k) - (∑ i, (r i : O) * d i) := by
  let T := ∑ i, (r i : O) * ∑ j, a i j
  let M := ∑ i, (r i : O) * d i
  by_cases u : IsUnit (l : O)
  · exact u.dvd
  let : Fact l.Prime := ⟨prime⟩
  let P := Ideal.span {(l : O)}
  let : CharP (O ⧸ P) l := CharP.quotient O l u
  let q := Ideal.Quotient.mk P
  let F := iterateFrobenius (O ⧸ P) l k
  have pow (i : ι) (j : Fin (d i)) : F (q (a i j)) = 1 := by
    change q (a i j) ^ (l ^ k) = 1
    rw [← map_pow,show (a i j) ^ (l ^ k) = 1 from roots i j,map_one]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
  rw [map_sub,sub_eq_zero,map_pow]
  change F (q T) = q M
  simp only [T,M,map_sum,map_mul,map_intCast,map_natCast,pow,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

/-- Frobenius on algebraic integers modulo ℓ takes a virtual trace of
ℓ^k-th roots to the corresponding virtual dimension. -/
theorem spectrum_frobenius {ι : Type*} [Fintype ι] (r : ι → ℤ) (d : ι → ℕ)
    {l : ℕ} (prime : l.Prime) (k : ℕ) (z : ∀ i, Fin (d i) → ℂ)
    (roots : ∀ i j, z i j ^ (l ^ k) = 1) :
    let t := ∑ i, (r i : ℂ) * ∑ j, z i j
    IsIntegral ℤ t ∧ ∃ c : ℂ, IsIntegral ℤ c ∧
      t ^ (l ^ k) - (∑ i, (r i : ℂ) * d i) = l * c := by
  let O := integralClosure ℤ ℂ
  let a (i : ι) (j : Fin (d i)) : O := ⟨z i j,
    IsIntegral.of_pow (pow_pos prime.pos k) (by rw [roots]; exact isIntegral_one)⟩
  let T := ∑ i, (r i : O) * ∑ j, a i j
  let M := ∑ i, (r i : O) * d i
  let e := (integralClosure ℤ ℂ).val
  have eq : e T = ∑ i, (r i : ℂ) * ∑ j, z i j := by
    simp only [T,map_sum,map_intCast,map_mul]; rfl
  have dv : (l : O) ∣ T ^ (l ^ k) - M :=
    frobenius_dvd r d prime k a fun i j => Subtype.ext (roots i j)
  obtain ⟨c,hc⟩ := dv
  refine ⟨eq ▸ T.property,c,c.property,?_⟩
  simpa only [map_sub,map_pow,eq,M,map_sum,map_mul,map_intCast,map_natCast] using! congrArg e hc

end CatLib.Frobenius.Tower
