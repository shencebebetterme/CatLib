/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:29:29 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Cauchy

/-! # The Frobenius–Schur exponent in prime spherical dimension -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Each prime in the exponent divides every integer multiple of the
spherical global dimension in the ring of algebraic integers. -/
theorem prime_dvd_dimension_multiple (P : PivotalStructure C) (hs : P.IsSpherical)
    {n : ℤ} {q : ℕ} (dim : sphericalDimensionInteger P ∣ (n : integralClosure ℤ ℂ))
    (hq : q.Prime) (h : q ∣ frobeniusSchurExponent P hs) : (q:ℤ) ∣ n := by
  let := Fact.mk hq
  let R := integralClosure ℤ ℂ
  let J := Ideal.span ({(q : ℤ)} : Set ℤ)
  let : J.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
  obtain ⟨Q,hQ,e⟩ := J.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R)
    (by
      intro z hz
      have a : z = 0 := FaithfulSMul.algebraMap_injective ℤ R
        ((RingHom.mem_ker.mp hz).trans (map_zero _).symm)
      exact a ▸ J.zero_mem)
  have m : (q:ℤ) ∈ J := Ideal.subset_span (Set.mem_singleton _)
  rw [← e,Ideal.mem_comap,map_natCast] at m
  obtain ⟨c,hb⟩ : q ∣ frobeniusSchurExponent P hs := h
  have mem := (categoricalCauchy P hs Q).mpr (by
    rw [hb,Nat.cast_mul];exact Ideal.mul_mem_right _ _ m)
  rw [← Ideal.mem_span_singleton]
  change n ∈ J
  rw [← e,Ideal.mem_comap,algebraMap_int_eq]
  exact Q.mem_of_dvd dim mem

theorem prime_dvd_dimension (P : PivotalStructure C) (hs : P.IsSpherical)
    {n q : ℕ} (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (n:ℂ))
    (hq : q.Prime) (h : q ∣ frobeniusSchurExponent P hs) : q ∣ n := by
  have d : sphericalDimensionInteger P = ((n:ℤ) : integralClosure ℤ ℂ) := by
    apply Subtype.ext
    change (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) =
      (((n:ℤ) : integralClosure ℤ ℂ):ℂ)
    simpa using dim
  exact_mod_cast prime_dvd_dimension_multiple P hs (dvd_of_eq d) hq h

theorem prime_power_exponent (P : PivotalStructure C) (hs : P.IsSpherical)
    {p b : ℕ} (hp : p.Prime)
    (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = ((p^b:ℕ):ℂ)) :
    ∃ n : ℕ, frobeniusSchurExponent P hs = p^n := by
  have unique {q : ℕ} (hq : q.Prime) (h : q ∣ frobeniusSchurExponent P hs) : q = p := by
    have m := prime_dvd_dimension P hs dim hq h
    exact Nat.prime_eq_prime_of_dvd_pow hq hp (show q ∣ p^b by exact_mod_cast m)
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (n := frobeniusSchurExponent P hs)
    (ribbonTwistLevel_pos _).ne' unique
  exact ⟨_,e⟩

theorem prime_exponent (P : PivotalStructure C) (hs : P.IsSpherical)
    {p : ℕ} (hp : p.Prime)
    (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (p:ℂ)) :
    ∃ n : ℕ, frobeniusSchurExponent P hs = p^n :=
  prime_power_exponent P hs (b := 1) hp (by simpa)

end CatLib.Codegree
