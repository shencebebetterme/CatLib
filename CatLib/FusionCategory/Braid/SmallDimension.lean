/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:08:19 +08:00
-/
module

public import CatLib.FusionCategory.Braid.FourthPower
public import CatLib.FusionCategory.OddSquarefree.Nondegenerate
public import CatLib.FusionCategory.Witt.IntegralPrimePower
public import CatLib.FusionCategory.Pointed.BraidImage

/-! # Integral modular categories with small square divisors -/

@[expose] public section
noncomputable section
namespace CatLib.CommonDivisor
open CategoryTheory MonoidalCategory
open FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
  (nd : IsMugerNondegenerate C) (h : IsIntegralFusion (C := C) ℂ)
  {N : ℕ} (dim : fusionGlobalFPDim (C := C) ℂ = N)

include nd h dim in
/-- In a nonpointed integral modular category the global dimension has
a square divisor whose square root is composite. -/
theorem composite_square (np : ¬ IsPointedTensorCategory (C := C)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p*q)^2 ∣ N := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨r,_⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (h.isWeaklyIntegral ℂ))
  choose d pos hd using h.exists_pos_nat
  have prime (i : SimpleClass C) (hi : ¬ IsTensorInvertible i.rep) :
      ∃ p : ℕ, p.Prime ∧ p ∣ d i ∧ p^2 ∣ N := by
    have ne : d i ≠ 1 := fun e =>
      hi (tensorInvertible_of_fusionFPDim_sq ℂ i (by rw [hd,e,Nat.cast_one,one_pow]))
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ne
    exact ⟨p,hp,dv,(pow_dvd_pow_of_dvd dv 2).trans
      (modular_square_dvd_global r (r.isModular_iff_isMugerNondegenerate.mpr nd)
        (h.isWeaklyIntegral ℂ) i dim (by rw [hd,Nat.cast_pow]))⟩
  have ex : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep := by
    by_contra! H
    exact np fun X s => (H (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X)
  obtain ⟨i,hi⟩ := ex
  obtain ⟨p,hp,_,dv⟩ := prime i hi
  by_cases all : ∀ j : SimpleClass C, ¬ IsTensorInvertible j.rep → p ∣ d j
  · refine ⟨p,p,hp,hp,?_⟩
    rw [← sq,← pow_mul]
    exact fourth_power nd d hd hp.one_lt all dim hi
  push Not at all
  obtain ⟨j,hj,ne⟩ := all
  obtain ⟨q,hq,div,dq⟩ := prime j hj
  have cop := (Nat.coprime_primes hp hq).mpr (show p ≠ q from fun e => ne (e.symm ▸ div))
  exact ⟨p,q,hp,hq,by rw [mul_pow]; exact ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd dv dq⟩

private theorem only_prime {p q r : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (d : r^2 ∣ p*q^3) : r = q := by
  by_contra e
  have le := Nat.le_of_dvd hp.pos
    ((((Nat.coprime_primes hr hq).mpr e).pow_left 2).pow_right 3 |>.dvd_of_dvd_mul_right d)
  have := hr.one_lt
  have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp
    ((dvd_pow_self r (by decide : 2 ≠ 0)).trans
      ((((Nat.coprime_primes hr hq).mpr e).pow_left 2).pow_right 3 |>.dvd_of_dvd_mul_right d))
  subst p
  nlinarith

include nd h dim in
/-- Propositions 4.11–12 together, allowing any divisor of pq³. -/
theorem pointed_pq_cube {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (dvd : N ∣ p*q^3) : IsPointedTensorCategory (C := C) := by
  by_contra np
  obtain ⟨a,b,ha,hb,d⟩ := composite_square nd h dim np
  rw [mul_pow] at d
  have e := only_prime hp ha hq ((dvd_mul_right _ _).trans (d.trans dvd))
  have f := only_prime hp hb hq ((dvd_mul_left _ _).trans (d.trans dvd))
  subst a; subst b
  have dv := (((Nat.coprime_primes hq hp).mpr ne.symm).pow_left 4).dvd_of_dvd_mul_left
    (show q^4 ∣ p*q^3 from by rw [show 4 = 2+2 by rfl,pow_add]; exact d.trans dvd)
  exact (Nat.pow_lt_pow_right hq.one_lt (by decide : 3 < 4)).not_ge
    (Nat.le_of_dvd (by have := hq.pos; positivity) dv)

include nd h dim in
theorem small_nonpointed (lt : N < 36) (np : ¬ IsPointedTensorCategory (C := C)) :
    N = 16 ∨ N = 32 := by
  obtain ⟨p,q,hp,hq,dv⟩ := composite_square nd h dim np
  have pos : 0 < N := by
    let := SimpleClass.fintype ℂ C
    have e := fusionGlobalFPDim_pos (C := C)
    rw [dim] at e; exact_mod_cast e
  have le := Nat.le_of_dvd pos dv
  have small : p*q < 6 := by nlinarith
  have := hp.two_le
  have := hq.two_le
  have a : p = 2 := by nlinarith
  have b : q = 2 := by nlinarith
  subst p; subst q
  norm_num at dv
  omega

include nd h dim in
/-- Proposition 4.13. The only nonpointed possibilities below 36 have
prime-power dimension. -/
theorem small_groupTheoretical (lt : N < 36) : IsGroupTheoreticalFusion ℂ C := by
  by_cases pt : IsPointedTensorCategory (C := C)
  · exact groupTheoretical_of_integral_nilpotent_braided h (nilpotent_of_pointed ℂ pt)
  rcases small_nonpointed nd h dim lt pt with e|e
  · exact groupTheoretical_of_integral_primePower (n := 4) Nat.prime_two h (by rw [dim,e]; rfl)
  · exact groupTheoretical_of_integral_primePower (n := 5) Nat.prime_two h (by rw [dim,e]; rfl)

include nd h dim in
theorem modular_propertyF (size : N < 36 ∨
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (N = p*q^2 ∨ N = p*q^3)) :
    ArtinBraid.PropertyF C := by
  apply IsGroupTheoreticalFusion.propertyF (k := ℂ)
  rcases size with lt|⟨p,q,hp,hq,ne,d⟩
  · exact small_groupTheoretical nd h dim lt
  apply groupTheoretical_of_integral_nilpotent_braided h
  apply nilpotent_of_pointed ℂ
  apply pointed_pq_cube nd h dim hp hq ne
  rcases d with d|d
  · rw [d]; exact mul_dvd_mul_left _ (pow_dvd_pow _ (by decide))
  · exact dvd_of_eq d

end CatLib.CommonDivisor
