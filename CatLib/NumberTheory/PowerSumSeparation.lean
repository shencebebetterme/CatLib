/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:53:46 +08:00
-/
module

public import CatLib.NumberTheory.WittTrace
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Separating a character by integral power sums

Suppose moments of order `p^n` tend to zero p-adically on a multiplicative
family of vectors. A coordinate isolated modulo p by a linear combination
has zero weight. The proof takes the same linear combination after raising
coefficients to `p^n`, then takes powers of that vector to kill the other
coordinates modulo arbitrarily high powers of p.

This is a finite argument for the isolated-character case of Lemma 4.2
in S. Palcoux, *Grothendieck rings of complex fusion categories: rank 5*.
It avoids choosing a common splitting field or passing to limits.
-/

@[expose] public section
noncomputable section
namespace CatLib.PowerSum
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {A X I J : Type*} [CommRing A] [Fintype I] [Fintype J]
    {p : ℕ} [hp : Fact p.Prime]

theorem frobenius_dvd (x : I → A) (n : ℕ) :
    (p : A) ∣ (∑ i, x i) ^ p ^ n - ∑ i, (x i) ^ p ^ n := by
  let P : Ideal A := Ideal.span {(p : A)}
  change _ ∣ _
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
  rcases subsingleton_or_nontrivial (A ⧸ P) with sub | nt
  · exact Subsingleton.elim _ _
  let : CharP (A ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr dvd_rfl)
  rw [map_sub,sub_eq_zero,map_pow,map_sum,map_sum,← iterateFrobenius_def,map_sum]
  simp only [map_pow,iterateFrobenius_def]

/-- Extract one coordinate from a weighted family of multiplicative functions.
The testing combination takes value zero on the other coordinates. -/
theorem isolated_dvd (b : X → J → A) (w : J → A)
    (u : X) (unit : ∀ j, b u j = 1)
    (mul : ∀ x y, ∃ z, ∀ j, b z j = b x j * b y j)
    (a : I → A) (v : I → X) (j₀ : J)
    (zero : ∀ j, j ≠ j₀ → ∑ i, b (v i) j * a i = 0)
    (cop : IsCoprime (p : A) (∑ i, b (v i) j₀ * a i))
    (m n : ℕ) (mom : ∀ x, (p : A)^m ∣ ∑ j, w j * (b x j) ^ p ^ n) :
    (p : A)^m ∣ w j₀ := by
  let N := p ^ n
  let c (j : J) := ∑ i, (b (v i) j * a i) ^ N
  have many (k : ℕ) (x : X) :
      (p : A)^m ∣ ∑ j, w j * c j ^ k * b x j ^ N := by
    induction k generalizing x with
    | zero => simpa only [pow_zero,mul_one] using mom x
    | succ k ih =>
      simp only [pow_succ,c,mul_sum,sum_mul]
      rw [sum_comm]
      apply dvd_sum
      intro i _
      obtain ⟨z,hz⟩ := mul (v i) x
      convert dvd_mul_of_dvd_left (ih z) (a i ^ N) using 1
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [hz,mul_pow,mul_pow]
      ring
  have diagonal : IsCoprime (p : A) (c j₀) := by
    obtain ⟨z,hz⟩ := frobenius_dvd (p := p) (fun i => b (v i) j₀ * a i) n
    apply IsCoprime.of_add_mul_left_right (z := z)
    rw [← hz,add_sub_cancel]
    exact cop.pow_right
  apply diagonal.pow.dvd_of_dvd_mul_right
  have total := many m u
  simp only [unit,one_pow,mul_one] at total
  rw [← add_sum_erase _ _ (mem_univ j₀)] at total
  have rest : (p : A)^m ∣ ∑ j ∈ univ.erase j₀, w j * c j ^ m := by
    apply dvd_sum
    intro j hj
    have h := frobenius_dvd (p := p) (fun i => b (v i) j * a i) n
    rw [zero j (mem_erase.mp hj).1,zero_pow (pow_pos hp.out.pos n).ne',zero_sub,
      dvd_neg] at h
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
  exact (dvd_add_left rest).mp total

local notation "O" => integralClosure ℤ ℂ

/-- Isolation works for algebraic weights. Clear their denominators just
once, independently of the moment and of the requested divisibility. -/
theorem isolated_zero (b : X → J → ℂ) (w : J → ℂ)
    (ib : ∀ x j, IsIntegral ℤ (b x j)) (aw : ∀ j, IsAlgebraic ℤ (w j))
    (u : X) (unit : ∀ j, b u j = 1)
    (mul : ∀ x y, ∃ z, ∀ j, b z j = b x j * b y j)
    (a : I → ℂ) (ia : ∀ i, IsIntegral ℤ (a i)) (v : I → X) (j₀ : J)
    (zero : ∀ j, j ≠ j₀ → ∑ i, b (v i) j * a i = 0)
    {z : ℂ} (iz : IsIntegral ℤ z) {f : ℕ}
    (eq : (∑ i, b (v i) j₀ * a i) * z = f) (cop : p.Coprime f)
    (mom : ∀ m : ℕ, ∃ n : ℕ, ∀ x : X,
      IsIntegral ℤ ((∑ j, w j * (b x j) ^ p ^ n) / (p : ℂ)^m)) :
    w j₀ = 0 := by
  choose r hr int using fun j => (aw j).exists_integral_multiple
  let d : ℂ := ∏ j, (r j : ℂ)
  have id : IsIntegral ℤ d := IsIntegral.prod _ fun j _ => isIntegral_intCast _
  have nd : d ≠ 0 := prod_ne_zero_iff.mpr fun j _ => Int.cast_ne_zero.mpr (hr j)
  have iw (j : J) : IsIntegral ℤ (d * w j) := by
    unfold d
    rw [← mul_prod_erase _ _ (mem_univ j),mul_right_comm,← zsmul_eq_mul]
    exact (int j).mul (IsIntegral.prod _ fun l _ => isIntegral_intCast _)
  let B (x) (j) : O := ⟨b x j,ib x j⟩
  let W (j) : O := ⟨d * w j,iw j⟩
  let A (i) : O := ⟨a i,ia i⟩
  have total (j) : ((∑ i, B (v i) j * A i : O) : ℂ) = ∑ i, b (v i) j * a i := by
    exact map_sum (O).val (fun i => B (v i) j * A i) _
  apply (mul_eq_zero.mp (show d * w j₀ = 0 from ?_)).resolve_left nd
  apply WittTrace.zero_of_all (p := p)
  intro m
  obtain ⟨n,hm⟩ := mom m
  have div : (p : O)^m ∣ W j₀ := by
    refine isolated_dvd B W u (fun j => Subtype.ext (unit j)) ?_ A v j₀ ?_ ?_ m n ?_
    · intro x y
      obtain ⟨t,ht⟩ := mul x y
      exact ⟨t,fun j => Subtype.ext (ht j)⟩
    · intro j hj
      exact Subtype.ext ((total j).trans (zero j hj))
    · apply IsCoprime.of_mul_right_left (z := (⟨z,iz⟩ : O))
      have h : (∑ i, B (v i) j₀ * A i) * (⟨z,iz⟩ : O) = f := by
        apply Subtype.ext
        change ((∑ i, B (v i) j₀ * A i : O) : ℂ) * z = _
        rw [total,eq]
        simp
      rw [h]
      simpa using cop.isCoprime.map (algebraMap ℤ (O))
    · intro x
      refine ⟨⟨_,id.mul (hm x)⟩,?_⟩
      apply Subtype.ext
      change (O).val (∑ j, W j * B x j ^ p ^ n) =
        (O).val ((p : O)^m * _)
      simp only [map_sum,map_mul,map_pow,map_natCast]
      change (∑ j, d * w j * b x j ^ p ^ n) =
        (p : ℂ)^m * (d * ((∑ j, w j * b x j ^ p ^ n) / (p : ℂ)^m))
      simp only [mul_assoc,← mul_sum]
      have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      field_simp
  obtain ⟨q,hq⟩ := div
  have val := congrArg (O).val hq
  change d * w j₀ = _ at val
  rw [val,map_mul,map_pow,map_natCast,mul_div_cancel_left₀ _ (pow_ne_zero m
    (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
  exact q.property

end CatLib.PowerSum
