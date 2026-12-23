/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:31:30 +08:00
-/
module

public import CatLib.NumberTheory.RealCyclotomicIntersection
public import Mathlib.FieldTheory.Relrank

/-! # Low-degree subfields of prime-power cyclotomic fields -/

@[expose] public section
namespace CatLib
open IntermediateField
set_option backward.isDefEq.respectTransparency false

/-- A subfield of degree below p in a p-power cyclotomic field is already
contained in the first layer. This also works at p = 2. -/
theorem prime_cyclotomic_descent {p n : ℕ} (hp : p.Prime)
    (K : IntermediateField ℚ ℂ) (sub : K ≤ indicatorValueField ℂ (p^(n+1)))
    (small : Module.finrank ℚ K < p) : K ≤ indicatorValueField ℂ p := by
  let J := indicatorValueField ℂ p
  let E := indicatorValueField ℂ (p^(n+1))
  have incl : J ≤ E := by
    apply adjoin_le_iff.mpr
    intro x hx
    apply subset_adjoin ℚ
    change x ^ (p^(n+1)) = 1
    rw [pow_succ',pow_mul,show x^p = 1 from hx,one_pow]
  have meet : J ⊔ K ≤ E := sup_le incl sub
  have d : Module.finrank ℚ J = p-1 := (indicatorValueField_degree hp.pos).trans
    (Nat.totient_prime hp)
  have e : Module.finrank ℚ E = p^n*(p-1) :=
    (indicatorValueField_degree (pow_pos hp.pos _)).trans (Nat.totient_prime_pow_succ hp n)
  have dp : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have ep : 0 < Module.finrank ℚ E := e.symm ▸ mul_pos (pow_pos hp.pos _) dp
  let : FiniteDimensional ℚ E := FiniteDimensional.of_finrank_pos ep
  let : FiniteDimensional ℚ ↥(J ⊔ K) := FiniteDimensional.of_injective
    (inclusion meet).toLinearMap (inclusion meet).injective
  let a := J.relfinrank (J ⊔ K)
  have eq : (p-1) * a = Module.finrank ℚ ↥(J ⊔ K) := by
    rw [← d]
    exact finrank_bot_mul_relfinrank le_sup_left
  have dv : a ∣ p^n := by
    apply Nat.dvd_of_mul_dvd_mul_left dp
    rw [eq,mul_comm (p-1),← e,← finrank_bot_mul_relfinrank meet]
    exact dvd_mul_right _ _
  have lt : a < p := by
    apply lt_of_mul_lt_mul_left _ dp.le
    rw [eq]
    apply lt_of_le_of_lt (finrank_sup_le J K)
    rw [d]
    exact Nat.mul_lt_mul_of_pos_left small dp
  have ap : 0 < a := Nat.pos_of_dvd_of_pos dv (pow_pos hp.pos _)
  have one := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ap lt)).pow_left n
  have o : a = 1 := one.symm.eq_one_of_dvd dv
  rw [o,mul_one,← d] at eq
  exact le_sup_right.trans (eq_of_le_of_finrank_eq le_sup_left eq).ge

end CatLib
