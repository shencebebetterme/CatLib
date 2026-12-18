/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:37:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourTwistOrder
public import CatLib.FusionCategory.Dimension.Cauchy

/-! # Cauchy's theorem and four-twist obstructions

If the spherical global dimension is an integer then every prime factor
of the twist level divides it as an ordinary integer. In a four-twist
counterexample this forces the product of the twists to be a sign.
The positive sign is possible only in odd global dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => (∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

theorem cauchy_nat {m q : ℕ} (hm : D = (m : ℂ)) (hq : q.Prime) :
    q ∣ m ↔ q ∣ frobeniusSchurExponent p hs := by
  let := Fact.mk hq
  let R := integralClosure ℤ ℂ
  let P := Ideal.span ({(q : ℤ)} : Set ℤ)
  obtain ⟨Q,hQ,e⟩ := P.exists_ideal_over_maximal_of_isIntegral (S := R)
    (by
      intro z hz
      have a : z = 0 := FaithfulSMul.algebraMap_injective ℤ R
        ((RingHom.mem_ker.mp hz).trans (map_zero _).symm)
      exact a ▸ P.zero_mem)
  have mem (n : ℕ) : q ∣ n ↔ (n : R) ∈ Q := by
    have h : q ∣ n ↔ (n : ℤ) ∈ P := by
      rw [Ideal.mem_span_singleton]
      exact_mod_cast Iff.rfl
    rw [h,← e]
    change algebraMap ℤ R (n : ℤ) ∈ Q ↔ _
    rw [map_natCast]
  have val : sphericalDimensionInteger p = (m : R) := by
    apply Subtype.ext
    change D = ((m : R) : ℂ)
    simpa using hm
  rw [mem,mem,← val]
  exact categoricalCauchy p hs Q

omit [Fintype (SimpleClass C)] in
private theorem spectrum_power {i : SimpleClass C} {a : ℂ} (ha : a ∈ spectrum p hs i) :
    a ^ frobeniusSchurExponent p hs = 1 := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  exact (ribbonTwistLevel_dvd_iff _ _).mp (dvd_refl _) b

/-- Purely spectral restrictions and the exceptional prime that would
have to fail to divide the global dimension. -/
def FourTest (i : SimpleClass C) : Prop :=
  ∀ a ∈ spectrum p hs i, ∀ b ∈ spectrum p hs i, ∀ c ∈ spectrum p hs i, ∀ t ∈ spectrum p hs i,
    (∀ z ∈ spectrum p hs i, z = a ∨ z = b ∨ z = c ∨ z = t) →
    let n := orderOf (-(a*b*c*t))
    (n = 1 ∨ IsPrimePow n) ∧
      (∀ q ∈ n.primeFactors, IsIntegral ℤ ((q : ℂ) / pivotalDimension ℂ p i.rep) ∧
        ¬ IsIntegral ℤ (D / (q : ℂ))) ∧
      (∀ m : ℕ, D = (m : ℂ) → a*b*c*t = -1 ∨ (a*b*c*t = 1 ∧ ¬ 2 ∣ m))

theorem four_test_of_failure (i : SimpleClass C) (e : i.rep ≅ i.repᘁ)
    (fail : ¬ IsIntegral ℤ (D / pivotalDimension ℂ p i.rep)) : FourTest p hs i := by
  let d := pivotalDimension ℂ p i.rep
  have unit : i ≠ fusionUnitClass ℂ := by
    intro h
    apply fail
    have eq : pivotalDimension ℂ p i.rep = 1 := by
      rw [h]
      exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
        (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
    rw [eq,div_one]
    exact (sphericalDimensionInteger p).property
  have nonunit : ¬ IsIntegral ℤ (1 / d) := by
    intro h
    apply fail
    have di : IsIntegral ℤ D := (sphericalDimensionInteger p).property
    simpa only [← mul_div_assoc,mul_one] using di.mul h
  intro a ha b hb c hc t ht cover
  obtain ⟨power,dvd⟩ := four_twist_order p hs i unit e nonunit ha hb hc ht cover
  let n := orderOf (-(a*b*c*t))
  let N := frobeniusSchurExponent p hs
  have no (q : ℕ) (h : q ∈ n.primeFactors) : ¬ IsIntegral ℤ (D / (q : ℂ)) := by
    intro hq
    apply fail
    have nz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp h).1.ne_zero
    simpa only [div_mul_div_cancel₀ nz] using hq.mul (dvd q h)
  refine ⟨power,fun q h => ⟨dvd q h,no q h⟩,?_⟩
  intro m hm
  have divides : n ∣ 2 * N := by
    apply orderOf_dvd_of_pow_eq_one
    have powerN : (a*b*c*t)^N = 1 := by
      unfold N
      rw [mul_pow,mul_pow,mul_pow,spectrum_power p hs ha,spectrum_power p hs hb,
        spectrum_power p hs hc,spectrum_power p hs ht]
      simp
    rw [pow_mul,neg_sq,← pow_mul,mul_comm 2,pow_mul,powerN,one_pow]
  have exclude (q : ℕ) (hq : q.Prime) (h : q ∣ n) : ¬ q ∣ m := by
    intro dv
    obtain ⟨r,eq⟩ := dv
    apply no q (Nat.mem_primeFactors.mpr ⟨hq,h,ne_zero_of_dvd_ne_zero
      (mul_ne_zero (by decide) (ribbonTwistLevel_pos _).ne') divides⟩)
    rw [hm,eq,Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne_zero)]
    exact isIntegral_natCast _
  by_cases one : n = 1
  · left
    have h : -(a*b*c*t) = 1 := orderOf_eq_one_iff.mp one
    exact neg_eq_iff_eq_neg.mp h
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd one
  have hn : ¬ q ∣ N := fun h => exclude q hq dv ((cauchy_nat p hs hm hq).mpr h)
  have two := (hq.dvd_mul.mp (dv.trans divides)).resolve_right hn
  have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp two
  subst q
  have n2 : n = 2 := by
    obtain ⟨k,hk⟩ := dv
    have d : k ∣ N := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hk ▸ divides)
    by_cases h : k = 1
    · omega
    obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd h
    exact (exclude r hr (rd.trans (by rw [hk]; exact dvd_mul_left _ _))
      ((cauchy_nat p hs hm hr).mpr (rd.trans d))).elim
  have root : (-(a*b*c*t)) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp n2.dvd
  rw [neg_sq] at root
  rcases sq_eq_one_iff.mp root with z | z
  · exact Or.inr ⟨z,exclude _ hq dv⟩
  · exact Or.inl z

end CatLib.Frobenius.Tower
