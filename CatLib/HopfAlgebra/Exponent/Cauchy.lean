/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:54:29 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Reflection
public import CatLib.HopfAlgebra.Exponent.Dimension
public import CatLib.HopfAlgebra.HigherIndicators.Cauchy

/-! # Cauchy's theorem for semisimple and cosemisimple Hopf algebras over every field -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open IntegralPairing Module
variable [IsSemisimpleRing H]

section
variable (R A : Type u) [CommRing R] [IsDomain R] [CharZero R] [Algebra R k]
    [IsLocalHom (algebraMap R k)] [Ring A] [HopfAlgebra R A] [Free R A] [Module.Finite R A]
    (e : k ⊗[R] A ≃ₐc[k] H) (co : IsCosemisimpleCoalgebra k H)
local notation "F" => FractionRing R
local notation "B" => FractionRing R ⊗[R] A

omit [CharZero R] [IsLocalHom (algebraMap R k)] in
include e co in
theorem lift_semisimple : IsSemisimpleRing (B) := by
  have tr := (larson_radford k H).mp ⟨inferInstance,co⟩
  rw [trace_antipode_sq_equiv e,trace_antipode_sq_scalar_extension] at tr
  have nz : LinearMap.trace R A (antipode R ^ 2) ≠ 0 := fun hz => tr (by rw [hz,map_zero])
  refine ((larson_radford (F) (B)).mpr ?_).1
  rw [trace_antipode_sq_scalar_extension]
  exact (map_ne_zero_iff _ (IsFractionRing.injective R (F))).mpr nz

include e co in
/-- Every finite free Hopf lift with semisimple and cosemisimple
special fiber has the same exponent on the generic fiber. -/
theorem exponent_lift : exponent (F) (B) = exponent k H := by
  have := lift_semisimple k H R A e co
  have inv := antipode_sq_eq_one (F) (B)
  obtain ⟨inv₀,nz⟩ := antipode_sq_and_finrank co
  have rank : finrank (F) (B) = finrank k H := by
    rw [← e.toLinearEquiv.finrank_eq,finrank_baseChange,finrank_baseChange]
  have h := cubic_charZero (F) (B)
  rw [rank] at h
  have eq (n : ℕ) : exponent (F) (B) ∣ n ↔ exponent k H ∣ n := by
    rw [← period_iff _ _ inv,← period_iff _ _ inv₀]
    constructor
    · exact fun hn => period_transport e (period_extend R A k (period_descend R A (F) hn))
    intro hn
    exact period_extend R A (F) (period_reflect R A k (period_descend R A (F) h)
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ nz) (period_transport e.symm hn))
  exact Nat.dvd_antisymm ((eq _).mpr dvd_rfl) ((eq _).mp dvd_rfl)

end

theorem cauchy_geometric [IsAlgClosed k] (co : IsCosemisimpleCoalgebra k H)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ finrank k H) : q ∣ exponent k H := by
  let p := ringChar k
  let := ringChar.charP k
  rcases CharP.char_is_prime_or_zero k p with hp | hp
  · let := Fact.mk hp
    let R := WittVector p k
    let := wittVector_charZero p k
    let := (WittVector.constantCoeff : R →+* k).toAlgebra
    let : IsLocalHom (algebraMap R k) :=
      ⟨fun a hu => WittVector.isUnit_of_coeff_zero_ne_zero a hu.ne_zero⟩
    obtain ⟨A, _, _, _, _, ⟨e⟩⟩ := hasWittBialgebraLift p co
    let := AntipodeLifting.of_special_fiber R A k e
    have := lift_semisimple k H R A e co
    rw [← exponent_lift k H R A e co]
    apply HigherIndicator.cauchy _ _ hq
    rwa [finrank_baseChange,← finrank_baseChange (R := k),e.toLinearEquiv.finrank_eq]
  · let : CharP k 0 := hp ▸ (inferInstance : CharP k p)
    let := CharP.charP_to_charZero k
    exact HigherIndicator.cauchy k H hq hd

/-- Etingof–Gelaki Question 5.1, in both directions. -/
theorem prime_dvd_iff (co : IsCosemisimpleCoalgebra k H) {p : ℕ} (hp : p.Prime) :
    p ∣ exponent k H ↔ p ∣ finrank k H := by
  refine ⟨fun h => hp.dvd_of_dvd_pow (h.trans (cubic k H co)),fun h => ?_⟩
  let K := AlgebraicClosure k
  obtain ⟨_,hc⟩ := semisimple_pair_baseChange K co
  rw [← baseChange k H K]
  exact cauchy_geometric K _ hc hp (by rw [finrank_baseChange]; exact h)

/-- Etingof–Gelaki Question 5.2, including the trivial power. -/
theorem prime_power_iff (co : IsCosemisimpleCoalgebra k H) {p : ℕ} (hp : p.Prime) :
    (∃ r : ℕ, exponent k H = p^r) ↔ (∃ s : ℕ, finrank k H = p^s) := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by
      intro z
      exact (antipode_sq_and_finrank co).2 (by simp [z])) ?_⟩
    intro q hq d
    rw [← prime_dvd_iff k H co hq,h] at d
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)
  rintro ⟨r,h⟩
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (finite k H co) ?_⟩
  intro q hq d
  rw [prime_dvd_iff k H co hq,h] at d
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)

end CatLib.HopfExponent
