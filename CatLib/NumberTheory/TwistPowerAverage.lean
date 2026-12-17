/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:04:04 +08:00
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Uniform averages of Galois conjugates of a root of unity -/
@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexConjugate

/-- Powering by an automorphism permutes the complete average of a twist
over the units of any common order. -/
theorem twistPowerAverage_galois {N : ℕ} [NeZero N] {x : ℂ} (root : x^N=1)
    (τ : ℂ ≃ₐ[ℚ] ℂ) :
    (∑ u : (ZMod N)ˣ, (τ x)^(u:ZMod N).val)=∑ u : (ZMod N)ˣ,x^(u:ZMod N).val := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N
  obtain ⟨a,_,cop,e⟩ := hz.isPrimitiveRoot_iff.mp (hz.map_of_injective τ.injective)
  obtain ⟨j,_,rfl⟩ := hz.eq_pow_of_pow_eq_one root
  let v := ZMod.unitOfCoprime a cop
  have term (u : (ZMod N)ˣ) : (τ (z^j))^(u:ZMod N).val=(z^j)^((v*u: (ZMod N)ˣ):ZMod N).val := by
    rw [map_pow,←e,←pow_mul,←pow_mul,←pow_mul]
    apply pow_eq_pow_of_modEq _ hz.pow_eq_one
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [v,ZMod.coe_unitOfCoprime,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm]
  simp_rw [term]
  exact Equiv.sum_comp (Equiv.mulLeft v) (fun u : (ZMod N)ˣ => (z^j)^(u:ZMod N).val)

/-- Choosing either sign for a residue preserves the real part of a
power of a root of unity. -/
theorem twistPower_real_of_signed_residue {N : ℕ} [NeZero N] {x : ℂ} (root : x^N=1)
    (u : (ZMod N)ˣ) {p : ℕ} (same : (p:ZMod N)=u ∨ (p:ZMod N)= -u) :
    (x^p).re=(x^(u:ZMod N).val).re := by
  rcases same with h | h
  · exact congrArg Complex.re (pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).mp
      (by rwa [ZMod.natCast_zmod_val])) root)
  · have inv : x^p*x^(u:ZMod N).val=1 := by
      rw [←pow_add]
      apply Eq.trans (pow_eq_pow_of_modEq (b:=0) _ root) (pow_zero _)
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp [h]
    have norm : ‖x^(u:ZMod N).val‖=1 := by
      rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one root (NeZero.ne N),one_pow]
    have eq := (eq_inv_of_mul_eq_one_left inv).trans (Complex.inv_eq_conj norm)
    simpa only [Complex.conj_re] using congrArg Complex.re eq

/-- The real sum at arbitrary signed prime representatives is independent
of the automorphism acting on the twist. -/
theorem twistPowerAverage_signed {N : ℕ} [NeZero N] {x : ℂ} (root : x^N=1)
    (p : (ZMod N)ˣ → ℕ) (same : ∀ u,((p u : ℕ):ZMod N)=u ∨ ((p u:ℕ):ZMod N)= -u)
    (τ : ℂ ≃ₐ[ℚ] ℂ) :
    (∑ u : (ZMod N)ˣ, ((τ x)^(p u)).re)=∑ u : (ZMod N)ˣ,(x^(u:ZMod N).val).re := by
  have tr : (τ x)^N=1 := by rw [←map_pow,root,map_one]
  simp_rw [fun u => twistPower_real_of_signed_residue tr u (same u)]
  rw [←Complex.re_sum,←Complex.re_sum,twistPowerAverage_galois root]

end CatLib
