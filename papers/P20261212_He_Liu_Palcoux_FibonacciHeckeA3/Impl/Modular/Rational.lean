/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Galois
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-! # The rational B column

S. Palcoux, *Noncommutative Grothendieck rings of complex fusion
categories: rank 7*, Theorem 9.2. At the excluded labels the scaled
vacuum entry is divisible by four in ℤ[φ]. Multiplying the corresponding
Verlinde eigenvalue by that quotient gives an integral rational number.
This directly forces the required divisibility of the B entries.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Modular.Datum

open CategoryTheory Matrix
open scoped Classical ComplexConjugate goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

variable (a : Datum) (h1 : a.Column 1)

private theorem quarter : a.S 2 0 = 1 / 4 := by
  have q := a.vacuum 2
  norm_num [col,scaledS,scaledSKey] at q
  linear_combination q / 60

private theorem integral_B (i : Label) : ∃ n : ℤ, (n : ℂ) = 4 * a.S i 2 := by
  have t := a.integral 2 i
  rw [a.quarter,a.symm 2 i] at t
  apply integer_of_fixed_complex
  · convert t using 1
    ring
  intro σ
  rw [map_mul,map_ofNat,a.fixed_B]

private theorem nz (i : Label) : a.S i 0 ≠ 0 := by
  intro e
  have q := a.vacuum i
  rw [e,mul_zero,col,eq_comm,Complex.ofReal_eq_zero] at q
  have p : (scaledSKey i 0).1 = 0 ∧ (scaledSKey i 0).2 = 0 :=
    GoldenRatio.coeff (by simpa [scaledS] using q)
  exact (show ∀ j, ¬ ((scaledSKey j 0).1 = 0 ∧ (scaledSKey j 0).2 = 0)
    by decide +kernel) i p

private theorem quarter_integral (i : Label) (p : i = 3 ∨ 9 ≤ i) :
    IsIntegral ℤ (15 * a.S i 0) := by
  have v : ∀ j : Label, j = 3 ∨ 9 ≤ j →
      (scaledSKey j 0).1 % 4 = 0 ∧ (scaledSKey j 0).2 % 4 = 0 := by decide +kernel
  obtain ⟨r,h⟩ := Int.dvd_of_emod_eq_zero (v i p).1
  obtain ⟨s,k⟩ := Int.dvd_of_emod_eq_zero (v i p).2
  have q := a.vacuum i
  simp only [col,scaledS,h,k] at q
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,Int.cast_mul,Int.cast_ofNat,Complex.ofReal_ofNat] at q
  rw [show 15 * a.S i 0 = r + (s : ℂ) * (φ : ℂ) by linear_combination q / 4,a.emb]
  have z := a.prim.isIntegral (by decide)
  exact (isIntegral_intCast ..).add ((isIntegral_intCast ..).mul
    (((isIntegral_one).add (z.pow 12)).add (z.pow 48)))

variable (u : Label → ℤ) (du : ∀ i, (u i : ℂ) = 4 * a.S i 2)

include du in
private theorem divisible (i : Label) (p : i = 3 ∨ 9 ≤ i) : 4 ∣ u i := by
  have z := (a.integral i 2).mul (a.quarter_integral i p)
  rw [show a.S i 2 / a.S i 0 * (15 * a.S i 0) = 15 * (u i : ℂ) / 4 by
    rw [du]
    field_simp [nz a i]] at z
  obtain ⟨r,hr⟩ := integer_of_fixed_complex z (by intro σ; simp [map_ofNat])
  have j : r * 4 = 15 * u i := by exact_mod_cast (eq_div_iff (by norm_num : (4:ℂ) ≠ 0)).mp hr
  omega

include du in
private theorem square_norm : ∑ i, u i ^ 2 = 16 := by
  have h := a.orth 2 2
  rw [ite_eq_left rfl] at h
  have k (i) : (u i : ℂ)^2 = 16 * (conj (a.S i 2) * a.S i 2) := by
    have q : a.S i 2 = (u i : ℂ) / 4 := by linear_combination -(du i) / 4
    rw [q]
    simp [map_ofNat]
    ring
  have p : ∑ i, (u i : ℂ)^2 = 16 := by
    simp_rw [k]
    rw [← Finset.mul_sum,h,mul_one]
  exact_mod_cast p

include du h1 in
private theorem first : u 0 = 1 ∧ u 1 = 1 := by
  have q := h1 2
  norm_num [twistOne,col,scaledS,scaledSKey] at q
  constructor
  · have x := du 0
    rw [a.symm 0 2,a.quarter] at x
    exact_mod_cast (show (u 0 : ℂ) = 1 by linear_combination x)
  have x := du 1
  rw [a.symm 1 2] at x
  exact_mod_cast (show (u 1 : ℂ) = 1 by linear_combination x + q / 15)

include du h1 in
private theorem zero_outside (i : Label) (p : i = 3 ∨ 9 ≤ i) : u i = 0 := by
  have n := a.square_norm u du
  have ne : i ≠ 0 := by intro h; subst i; exact (by decide : ¬ ((0 : Label) = 3 ∨ 9 ≤ (0 : Label))) p
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at n
  have t := (a.first h1 u du).1
  have b := Finset.single_le_sum (f := fun k => u k ^ 2) (fun k _ => sq_nonneg (u k))
    (show i ∈ Finset.univ.erase (0 : Label) from Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
  obtain ⟨j,e⟩ := a.divisible u du i p
  by_contra nz
  have ge : 1 ≤ j ^ 2 := by
    have : j ≠ 0 := by omega
    exact Int.add_one_le_of_lt (sq_pos_of_ne_zero this)
  rw [t,one_pow] at n
  rw [e] at b
  nlinarith

private def support : Finset Label := {0,1,2,4,5,6,7,8}

private theorem outside : ∀ i : Label, i ∉ support → i = 3 ∨ 9 ≤ i := by decide +kernel

private theorem short_sum {A : Type*} [AddCommMonoid A] (s : ∀ i, i = 3 ∨ 9 ≤ i → u i = 0)
    (f : Label → A) (z : ∀ j, u j = 0 → f j = 0) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 4 + (f 5 + (f 6 + (f 7 + f 8)))))) := by
  have h : ∑ i ∈ support, f i = ∑ i, f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => z _ (s _ (outside i hi))
  rw [← h]
  simp [support]

private theorem fourth : (a.z ^ 15) ^ 2 = -1 := by
  have p : (a.z^30)^2 = 1 := by rw [← pow_mul]; exact a.prim.pow_eq_one
  have n : a.z^30 ≠ 1 := fun e => (by decide : ¬ 60 ∣ 30) (a.prim.dvd_of_pow_eq_one 30 e)
  rw [← pow_mul]
  exact (sq_eq_one_iff.mp p).resolve_left n

private theorem root : a.z ^ 45 = -(a.z ^ 15) := by
  rw [show 45 = 15*2+15 from rfl,pow_add,pow_mul,a.fourth,neg_one_mul]

private theorem fourth_inv : (a.z ^ 15)⁻¹ = -(a.z ^ 15) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg,← sq,a.fourth,neg_neg]

include du in
private theorem pairing : ∑ i, col 0 i * u i = 0 := by
  have p := a.orth 0 2
  rw [ite_eq_right (by decide : (0 : Label) ≠ 2)] at p
  calc
    _ = 240 * ∑ i, conj (a.S i 0) * a.S i 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := congrArg (starRingEnd ℂ) (a.vacuum i)
      rw [map_mul,map_ofNat,col,Complex.conj_ofReal] at h
      rw [du,col,← h]
      ring
    _ = _ := by rw [p,mul_zero]

include du in
private theorem twisted_pairing : ∑ i, col 0 i * (a.t i)⁻¹ * u i = 60 := by
  calc
    _ = 240 * ∑ i, (a.S 0 i * (a.t i)⁻¹) * a.S i 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [du,← a.vacuum,a.symm 0 i]
      ring
    _ = _ := by rw [a.braid,a.symm 0 2,a.quarter];norm_num [t,twistExponent]

include du h1 in
private theorem equations :
    6 + 5*u 2 + u 4 + 5*(u 5 + u 6 + u 7 + u 8) = 0 ∧ 5*u 2 + u 4 = 14 := by
  have p := a.pairing u du
  have b := a.twisted_pairing u du
  have s := a.zero_outside h1 u du
  rw [short_sum u s _ (by intro j hj; simp [hj])] at p b
  obtain ⟨r,q⟩ := a.first h1 u du
  norm_num [col,scaledS,scaledSKey,r,q,t,twistExponent,a.root,a.fourth_inv] at p b
  constructor
  · suffices h : (6:ℂ) + 5*u 2 + u 4 + 5*(u 5 + u 6 + u 7 + u 8 : ℂ) = 0 by
      exact_mod_cast h
    linear_combination p / 3
  let m := 5*u 2 + u 4 - 14
  let n := 5 * (u 7 + u 8 - u 5 - u 6)
  have e : (m : ℂ) + a.z ^ 15 * n = 0 := by
    dsimp only [m,n]
    push_cast
    linear_combination b / 3
  have q : m^2 + n^2 = 0 := by
    suffices g : (m : ℂ)^2 + (n : ℂ)^2 = 0 by exact_mod_cast g
    linear_combination ((m : ℂ) - a.z ^ 15 * n) * e + (n : ℂ)^2 * a.fourth
  exact sub_eq_zero.mp (show m = 0 by nlinarith [sq_nonneg m,sq_nonneg n])

private theorem saturated (b y p q r s : ℤ)
    (norm : b^2 + y^2 + p^2 + q^2 + r^2 + s^2 = 14)
    (orth : 6 + 5*b + y + 5*(p+q+r+s) = 0) (eq : 5*b + y = 14) :
    b = 3 ∧ y = -1 ∧ p = -1 ∧ q = -1 ∧ r = -1 ∧ s = -1 := by
  have sum : p+q+r+s = -4 := by omega
  have upper : b^2 + y^2 ≤ 10 := by
    nlinarith [sq_nonneg (p+1),sq_nonneg (q+1),sq_nonneg (r+1),sq_nonneg (s+1)]
  have e : b = 3 := by
    have lo : -3 ≤ y := by by_contra! ne; nlinarith [sq_nonneg b]
    have hi : y ≤ 3 := by by_contra! ne; nlinarith [sq_nonneg b]
    omega
  have e' : y = -1 := by omega
  have h : (p+1)^2 + (q+1)^2 + (r+1)^2 + (s+1)^2 = 0 := by
    rw [e,e'] at norm
    linarith
  refine ⟨e,e',?_,?_,?_,?_⟩ <;>
    nlinarith [sq_nonneg (p+1),sq_nonneg (q+1),sq_nonneg (r+1),sq_nonneg (s+1)]

include h1 in
/-- The integer column of the unique twist-one label of normalized
dimension one quarter. -/
theorem column2 : a.Column 2 := by
  choose u du using a.integral_B
  have v := a.square_norm u du
  have s := a.zero_outside h1 u du
  rw [short_sum u s _ (by intro j hj; simp [hj])] at v
  obtain ⟨r,q⟩ := a.first h1 u du
  rw [r,q] at v
  obtain ⟨eq₁,eq₂⟩ := a.equations h1 u du
  obtain ⟨b,y,w,x,k,l⟩ := saturated (u 2) (u 4) (u 5) (u 6) (u 7) (u 8)
    (by linarith) eq₁ eq₂
  intro i
  change 60 * a.S i 2 = col 2 i
  rw [show 60 * a.S i 2 = 15 * (u i : ℂ) by rw [du];ring]
  by_cases f : i ∈ support
  · simp only [support,Finset.mem_insert,Finset.mem_singleton] at f
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [r,q,b,y,w,x,k,l,col,scaledS,scaledSKey]
  have key : ∀ i : Label, i ∉ support → scaledSKey i 2 = (0,0) := by decide +kernel
  simp [s i (outside i f),col,scaledS,key i f]

/-- For a real column indexed by a twist-one simple, the forward
twist obeys the companion relation to `Datum.braid` on that column. -/
theorem forward_column (j : Label) (tj : a.t j = 1)
    (real : ∀ i, conj (a.S i j) = a.S i j) (i : Label) :
    ∑ k, a.S i k * a.t k * a.S k j = (a.t i)⁻¹ * a.S i j := by
  have orth (l : Label) : ∑ k, a.S l k * a.S k j = if l = j then 1 else 0 := by
    have e := a.orth j l
    simp only [real] at e
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (e.trans ?_)
    · rw [a.symm l k,mul_comm]
    by_cases q : l = j
    · simp [q]
    rw [ite_eq_right q,ite_eq_right (Ne.symm q)]
  have h : a.t i ≠ 0 := pow_ne_zero _ (a.prim.ne_zero (by decide))
  apply mul_left_cancel₀ h
  rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]
  calc
    _ = ∑ k, (∑ l, a.S i l * (a.t l)⁻¹ * a.S l k) * a.S k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [a.braid]
      ring
    _ = ∑ l, a.S i l * (a.t l)⁻¹ * (∑ k, a.S l k * a.S k j) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [Finset.mul_sum,mul_assoc]
    _ = _ := by simp [orth,tj]

variable (h2 : a.Column 2)

include h2 in
private theorem real_B (i : Label) : conj (a.S i 2) = a.S i 2 := by
  have b : 60 * a.S i 2 = col 2 i := h2 i
  apply mul_left_cancel₀ (show (60 : ℂ) ≠ 0 by norm_num)
  have r := congrArg (starRingEnd ℂ) b
  rw [map_mul,map_ofNat,col,Complex.conj_ofReal] at r
  exact r.trans b.symm

private def combination (i : Label) : ℂ :=
  (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) +
    3 * (if i = 2 then 1 else 0) - (if i = 4 then 1 else 0)

include h2 in
private theorem combine_B (i : Label) :
    2 * (a.t i + (a.t i)⁻¹) * a.S i 2 = combination i := by
  have b : 60 * a.S i 2 = col 2 i := h2 i
  rw [show a.S i 2 = col 2 i / 60 by linear_combination b / 60]
  by_cases f : i ∈ support
  · simp only [support,Finset.mem_insert,Finset.mem_singleton] at f
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [col,scaledS,scaledSKey,combination,t,twistExponent,a.root,a.fourth_inv]
  have key : ∀ i : Label, i ∉ support → scaledSKey i 2 = (0,0) := by decide +kernel
  have w := key i f
  simp only [support,Finset.mem_insert,Finset.mem_singleton,not_or] at f
  simp [col,scaledS,w,combination,f]

include h2 in
private theorem combine_fixed (i : Label) :
    a.S i 0 + a.S i 1 + 3 * a.S i 2 - a.S i 4 = combination i := by
  have tj : a.t 2 = 1 := by norm_num [t,twistExponent]
  calc
    _ = ∑ k, a.S i k * combination k := by
      simp only [combination,mul_sub,mul_add,← mul_assoc,Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      simp [mul_ite]
      ring
    _ = 2 * ((∑ k, a.S i k * a.t k * a.S k 2) +
        ∑ k, a.S i k * (a.t k)⁻¹ * a.S k 2) := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← a.combine_B h2 k]
      ring
    _ = _ := by
      rw [a.forward_column 2 tj (a.real_B h2),a.braid,tj,← a.combine_B h2]
      ring

private theorem combination_cols (i : Label) :
    col 0 i + col 1 i + 3 * col 2 i - col 4 i = 60 * combination i := by
  fin_cases i <;> norm_num [col,scaledS,scaledSKey,combination] <;> ring

include h1 h2 in
/-- The twist-even part of the B column recovers the fourth nonvacuum
column without an additional integrality argument. -/
theorem column4 : a.Column 4 := by
  intro i
  have e : 60 * a.S i 1 = col 1 i := h1 i
  have f : 60 * a.S i 2 = col 2 i := h2 i
  change 60 * a.S i 4 = col 4 i
  linear_combination a.vacuum i + e + 3 * f - 60 * a.combine_fixed h2 i + combination_cols i

end CatLib.MoritaClassification.Modular.Datum
