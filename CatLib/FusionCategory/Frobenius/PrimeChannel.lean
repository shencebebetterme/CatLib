/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:39:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SquareChannel
public import CatLib.FusionCategory.Frobenius.OrbitGram
public import CatLib.FusionCategory.Frobenius.PrimeRotation

/-! # Prime tensor powers of a simple with a short local twist period

If raising the twists above a self-dual simple to a prime exponent p acts
as identity or inversion, the central induction of its p-fold tensor
power differs from its induction by p times an effective class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "t" => twistScalar ℂ (R)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)
local notation "S" => centerNormalizedS p (R)
local notation "q" => generalizedIndicator p (R) (centerBraidingTwist_induced p)

theorem signed_prime_phase {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) {n m : ℕ} (prime : n.Prime) {z : ℂ} (nz : z ≠ 0)
    (power : A^n = z • 1) {a : ℂ} (phase : m ≠ 0 → a^n = z)
    {s : ℂ} (sign : s = 1 ∨ s = -1)
    (trace : LinearMap.trace ℂ V A = s * (m : ℂ) * a) :
    ∃ k : ℕ, Module.finrank ℂ V = (if s = 1 then m else (n-1)*m) + n * k := by
  have root : ∃ b : ℂ, b^n = z ∧ LinearMap.trace ℂ V A = s * (m : ℂ) * b := by
    by_cases h : m = 0
    · obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq z prime.pos
      exact ⟨b,hb,by simpa [h] using trace⟩
    exact ⟨a,phase h,trace⟩
  obtain ⟨b,hb,htr⟩ := root
  have live : b ≠ 0 := fun e => nz (hb.symm.trans (by rw [e,zero_pow prime.ne_zero]))
  refine prime_rotation (b⁻¹ • A) prime ?_ sign ?_
  · rw [smul_pow,inv_pow,hb,power,smul_smul,inv_mul_cancel₀ nz,one_smul]
  rw [map_smul,htr,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ live,mul_one]

private theorem prime_phase {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) {n m : ℕ} (prime : n.Prime) {z : ℂ} (nz : z ≠ 0)
    (power : A^n = z • 1) {a : ℂ} (phase : m ≠ 0 → a^n = z)
    (trace : LinearMap.trace ℂ V A = (m : ℂ) * a) :
    ∃ k : ℕ, Module.finrank ℂ V = m + n * k := by
  simpa only [ite_true] using signed_prime_phase A prime nz power phase
    (s := 1) (.inl rfl) (by rwa [one_mul])

theorem prime_channel (x : I) (sd : x.rep ≅ x.repᘁ) {n : ℕ} (prime : (n+1).Prime)
    (period : (∀ z ∈ spectrum p hs x, z^(n+1) = z) ∨
      (∀ z ∈ spectrum p hs x, z^(n+1) = z⁻¹)) (b : J) :
    ∃ k : ℕ, Module.finrank ℂ (b.rep.1 ⟶ tensorPowerObject x.rep (n+1)) = B x b + (n+1) * k := by
  let f (j : J) := Module.finrank ℂ (j.rep.1 ⟶ x.rep)
  have val (j : J) : f j = B x j := (simple_hom_finrank_swap ℂ x.rep j.rep.1).symm
  have mem (j : J) (hj : B x j ≠ 0) : t j ∈ spectrum p hs x :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  let A := (generalizedRotationUnit p (R) (centerBraidingTwist_induced p) b x.rep n).val
  have pow : A^(n+1) = (t b)⁻¹ • 1 := by
    rw [show A = _ from generalizedRotationUnit_val p (R) (centerBraidingTwist_induced p) b x.rep n]
    exact generalizedRotationLinear_pow_simple p (R) (centerBraidingTwist_induced p) b x.rep n
  have tr (m : ℕ) : q b x.rep m 1 =
      ∑ j : J, conj (S j b) * ((t j)^(m+1) * (f j : ℂ)) := by
    rw [centerWindingOneFormula p hs (R) (centerBraidingTwist_induced p)]
    rfl
  have start : q b x.rep 0 1 = (B x b : ℂ) * (t b)⁻¹ := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,generalizedIndicator_degree_one,pow_one,← val]
  have endval : LinearMap.trace ℂ _ A = q b x.rep n 1 := by rw [generalizedIndicator,zpow_one]
  have nz := inv_ne_zero (centerTwistScalar_ne_zero (R) b)
  rcases period with h|h
  · apply prime_phase A prime nz pow (a := (t b)⁻¹)
    · intro hb; rw [inv_pow,h _ (mem b hb)]
    rw [endval,← start,tr,tr]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : B x j = 0
    · simp [val,hj]
    rw [h _ (mem j hj),zero_add,pow_one]
  apply prime_phase A prime nz pow (a := t b) (fun hb => h _ (mem b hb))
  have e : conj (q b x.rep 0 1) = (B x b : ℂ) * t b := by
    rw [start,map_mul,map_natCast,Complex.inv_eq_conj (ribbonTwist_norm_one (R) b),Complex.conj_conj]
  rw [endval,← e,tr,tr,map_sum]
  let δ := fusionDualClass (C := Center C) ℂ
  let d := (fusionDualClass_involutive (C := Center C) ℂ).toPerm δ
  refine Fintype.sum_equiv d _ _ fun j => ?_
  have mult : f (d j) = f j :=
    (Linear.homCongr ℂ (Iso.refl _) sd).finrank_eq.trans (dual_restriction_multiplicity ℂ j x.rep)
  have sm : S (d j) b = conj (S j b) := by
    change (R).sMatrix ℂ (fusionDualClass ℂ j) b / D = conj ((R).sMatrix ℂ j b / D)
    rw [sMatrix_dual_left,map_div₀]
    simp only [map_sum,map_pow,sphericalDimension_real p hs]
  rw [sm,mult,show t (d j) = t j from ribbonTwist_dual (R) j,map_mul,map_mul,map_natCast,
    Complex.conj_conj,zero_add,pow_one,← Complex.inv_eq_conj (ribbonTwist_norm_one (R) j)]
  by_cases hj : B x j = 0
  · simp [val,hj]
  rw [h _ (mem j hj)]

/-- A test using only tensor multiplicities and the Gram matrix of the
induction functor. The latter is also computed by the fusion rules. -/
def PowerGram (x : I) (m : ℕ) : Prop :=
  ∀ i : I, ∃ k : ℕ, (∑ j : I, Module.finrank ℂ (j.rep ⟶ tensorPowerObject x.rep m) *
    mixedGram i j) = mixedGram i x + m*k

theorem power_gram_of_channels (x : I) (m : ℕ)
    (channels : ∀ b : J, ∃ k : ℕ, Module.finrank ℂ (b.rep.1 ⟶ tensorPowerObject x.rep m) =
      B x b + m * k) : PowerGram x m := by
  choose k hk using channels
  intro i
  refine ⟨∑ b : J, B i b * k b,?_⟩
  simp only [mixedGram,← induction_gram_tensor,mul_sum]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have e := hom_finrank_image ℂ (𝟭 C) b.rep.1 (tensorPowerObject x.rep m)
  change Module.finrank ℂ (b.rep.1 ⟶ tensorPowerObject x.rep m) =
    ∑ j : I, Module.finrank ℂ (j.rep ⟶ tensorPowerObject x.rep m) *
      Module.finrank ℂ (b.rep.1 ⟶ j.rep) at e
  rw [hk] at e
  have val (j : I) : B j b = Module.finrank ℂ (b.rep.1 ⟶ j.rep) :=
    simple_hom_finrank_swap ℂ j.rep b.rep.1
  calc
    _ = B i b * (∑ j : I, Module.finrank ℂ (j.rep ⟶ tensorPowerObject x.rep m) *
        Module.finrank ℂ (b.rep.1 ⟶ j.rep)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [val j]
      ring
    _ = _ := by rw [← e]; ring

theorem fourth_prime_channels (x : I) (sd : x.rep ≅ x.repᘁ)
    (roots : ∀ z ∈ spectrum p hs x, z^4 = 1) {m : ℕ} (prime : m.Prime) (odd : Odd m) :
    ∀ b : J, ∃ k : ℕ, Module.finrank ℂ (b.rep.1 ⟶ tensorPowerObject x.rep m) = B x b + m * k := by
  cases m with
  | zero => exact (Nat.not_prime_zero prime).elim
  | succ n =>
    apply prime_channel p hs x sd prime
    obtain ⟨k,hk⟩ := odd
    rcases Nat.even_or_odd k with ⟨l,hl⟩ | ⟨l,hl⟩
    · left
      intro z hz
      rw [show n+1 = 4*l+1 by omega,pow_succ,pow_mul,roots z hz,one_pow,one_mul]
    right
    intro z hz
    have e : z^(n+1) * z = 1 := by
      rw [← pow_succ,show n+1+1 = 4*(l+1) by omega,pow_mul,roots z hz,one_pow]
    exact eq_inv_of_mul_eq_one_left e

end CatLib.Frobenius.Tower
