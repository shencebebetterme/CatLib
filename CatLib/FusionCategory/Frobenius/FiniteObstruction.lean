/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:49:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedPair
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-! # A finite quotient detecting failure of divisibility

Keep the numerator nonzero while killing the denominator. Maximality
of the ideal makes the image of the numerator a multiple of every
nonzero element of the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open scoped Classical NumberField
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Residue

theorem separate {A : Type} [CommRing A] [Ring.HasFiniteQuotients A]
    (x D : A) (nz : x ≠ 0) (miss : ¬ x ∣ D) :
    ∃ (R : Type) (_ : CommRing R) (_ : Finite R) (v : A →+* R),
      Function.Surjective v ∧ v x = 0 ∧ v D ≠ 0 ∧ ∀ r : R, r ≠ 0 → r ∣ v D := by
  let P : Set (Ideal A) := {J | x ∈ J ∧ D ∉ J}
  have mem : Ideal.span {x} ∈ P := by
    simp [P,Ideal.mem_span_singleton,miss]
  obtain ⟨J,⟨jx,jd⟩,maximal⟩ := exists_maximal_of_wellFoundedGT P ⟨_,mem⟩
  have ne : J ≠ ⊥ := fun h => nz (Ideal.mem_bot.mp (h ▸ jx))
  let := Ring.HasFiniteQuotients.finiteQuotient ne
  let v := Ideal.Quotient.mk J
  refine ⟨A ⧸ J,inferInstance,inferInstance,v,Ideal.Quotient.mk_surjective,Ideal.Quotient.eq_zero_iff_mem.mpr jx,
    fun z => jd (Ideal.Quotient.eq_zero_iff_mem.mp z),?_⟩
  intro r nr
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  have h : D ∈ J ⊔ Ideal.span {a} := by
    by_contra no
    have le : J ⊔ Ideal.span {a} ≤ J := maximal ⟨Submodule.mem_sup_left jx,no⟩ le_sup_left
    exact nr (Ideal.Quotient.eq_zero_iff_mem.mpr
      (le (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton a)))))
  obtain ⟨z,hz,b,hb,eq⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨v c,by rw [← eq,map_add,map_mul,show v z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,zero_add]⟩

variable {R : Type} [CommRing R] [Finite R] {D : R}

/-- The numerator detects units by multiplication. -/
theorem unit_of_mul_ne (soc : ∀ r : R, r ≠ 0 → r ∣ D) {r : R}
    (nz : r * D ≠ 0) : IsUnit r := by
  refine isUnit_iff_exists_inv.mpr (Finite.surjective_of_injective (f := fun a => r * a) ?_ 1)
  intro a b e
  change r*a = r*b at e
  by_contra ne
  obtain ⟨t,h⟩ := soc _ (sub_ne_zero.mpr ne)
  apply nz
  rw [h,← mul_assoc,mul_sub,e,sub_self,zero_mul]

theorem residue_prime (nz : D ≠ 0) (soc : ∀ r : R, r ≠ 0 → r ∣ D) :
    ∃ l : ℕ, l.Prime ∧ (l : R)*D = 0 ∧
      ∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : R) := by
  have ne : addOrderOf D ≠ 1 := by simpa using nz
  obtain ⟨l,hp,k,hk⟩ := Nat.exists_prime_and_dvd ne
  have van : (l : R)*D = 0 := by
    by_contra h
    have hu := unit_of_mul_ne soc h
    have v := addOrderOf_nsmul_eq_zero D
    rw [hk,nsmul_eq_mul,Nat.cast_mul,mul_assoc] at v
    have dv : addOrderOf D ∣ k :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul]; exact hu.mul_right_eq_zero.mp v)
    have pos := addOrderOf_pos D
    have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pos : 0 < l*k)
    have le := Nat.le_of_dvd kp dv
    nlinarith [hp.two_le]
  refine ⟨l,hp,van,fun m hm => unit_of_mul_ne soc ?_⟩
  intro z
  have cop : IsCoprime (l : ℤ) m := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hm
  obtain ⟨u,v,e⟩ := cop
  have e' : (u : R)*l + (v : R)*m = 1 := by
    simpa using congrArg (fun z : ℤ => (z : R)) e
  apply nz
  rw [← one_mul D,← e',add_mul,mul_assoc,mul_assoc,van,z,mul_zero,mul_zero,add_zero]

variable (K : IntermediateField ℚ ℂ)

def emb : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)

theorem injective : Function.Injective (emb K) :=
  (algebraMap K ℂ).injective.comp RingOfIntegers.coe_injective

theorem divides_iff (x D : 𝓞 K) (ne : emb K x ≠ 0) :
    x ∣ D ↔ IsIntegral ℤ (emb K D / emb K x) := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [map_mul,mul_div_cancel_left₀ _ ne]
    exact (RingOfIntegers.isIntegral t).map (emb K).toIntAlgHom
  · intro h
    let q : K := (D : K) / (x : K)
    have iq : IsIntegral ℤ q := by
      apply (isIntegral_algebraMap_iff (B := ℂ)).mp
      rw [show q = (D : K) / (x : K) from rfl,map_div₀]
      exact h
    refine ⟨⟨q,iq⟩,injective K ?_⟩
    rw [map_mul,show emb K ⟨q,iq⟩ = emb K D / emb K x from map_div₀ (algebraMap K ℂ) _ _,
      mul_div_cancel₀ _ ne]


variable {ι : Type*} [Fintype ι] (w : ι → ℂ)

def field : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range w)

theorem numberField (int : ∀ i, IsIntegral ℤ (w i)) : NumberField (field w) := by
  have : FiniteDimensional ℚ (field w) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨i,rfl⟩
      exact (int i).tower_top)
  exact { to_finiteDimensional := this }

def lift (int : ∀ i, IsIntegral ℤ (w i)) (i : ι) : 𝓞 (field w) :=
  ⟨⟨w i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩,
    (isIntegral_algebraMap_iff (B := ℂ)).mp (int i)⟩

omit [Fintype ι] in
theorem lift_val (int : ∀ i, IsIntegral ℤ (w i)) (i : ι) :
    emb (field w) (lift w int i) = w i := rfl

/-- Reduction of a nonintegral quotient. The finite ring is allowed to
have nilpotents, since a field quotient can kill the numerator too. -/
theorem reduce (int : ∀ i, IsIntegral ℤ (w i)) (x : ι) (nz : w x ≠ 0)
    (miss : ¬ IsIntegral ℤ ((∑ i, w i ^ 2) / w x)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Finite R) (v : 𝓞 (field w) →+* R),
      Function.Surjective v ∧ v (lift w int x) = 0 ∧ v (∑ i, lift w int i ^ 2) ≠ 0 ∧
      ∀ r : R, r ≠ 0 → r ∣ v (∑ i, lift w int i ^ 2) := by
  let := numberField w int
  let := Ring.HasFiniteQuotients.of_module_finite ℤ (𝓞 (field w))
  apply separate
  · exact fun h => nz ((lift_val w int x).symm.trans (by rw [h,map_zero]))
  · rw [divides_iff _ _ _ (by rwa [lift_val]),map_sum]
    simpa only [map_pow,lift_val] using miss

omit [Finite R] in
theorem survives (v : 𝓞 K →+* R) {D t : 𝓞 K} (hd : v D ≠ 0)
    (nz : emb K t ≠ 0) (div : IsIntegral ℤ (emb K D / emb K t)) :
    v t ≠ 0 := by
  obtain ⟨c,h⟩ := (divides_iff K t D nz).mpr div
  intro z
  exact hd (by rw [h,map_mul,z,zero_mul])

end Residue
end CatLib.Frobenius.Tower
