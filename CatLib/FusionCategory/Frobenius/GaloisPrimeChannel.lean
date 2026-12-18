/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:44:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeChannel

/-! # Prime tensor powers at arbitrary local twist levels

The modular Galois permutation and its signs are shared by all labels
for which the prime acts on the twists as prescribed. Only the twists
actually present above the label need to satisfy the power equation.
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

theorem prime_transport (σ : ℂ ≃+* ℂ) :
    ∃ (π : Equiv.Perm J) (ε : J → ℂ), (∀ b, ε b = 1 ∨ ε b = -1) ∧
    (∀ b, t (π b) = σ (σ (t b))) ∧
    ∀ x : I, ∀ n : ℕ, n.Prime → (∀ z ∈ spectrum p hs x, σ z = z^n) →
      ∀ b : J, ∃ k : ℕ, Module.finrank ℂ ((π b).rep.1 ⟶ tensorPowerObject x.rep n) =
        (if ε b = 1 then B x b else (n-1) * B x b) + n*k := by
  obtain ⟨π,ε,sign,col,move⟩ := centerHopf_galois_permutation p hs (R)
    (centerBraidingTwist_induced p) σ
  have gal (b : J) := centerSquaredTwistSymmetry p hs (R) (centerBraidingTwist_induced p) σ b (π b) (move b)
  refine ⟨π,ε,sign,fun b => (gal b).symm,?_⟩
  rintro x (_|n) prime act b
  · exact (Nat.not_prime_zero prime).elim
  let f (j : J) := Module.finrank ℂ (j.rep.1 ⟶ x.rep)
  have val (j : J) : f j = B x j := (simple_hom_finrank_swap ℂ x.rep j.rep.1).symm
  have power (j : J) (hj : B x j ≠ 0) : σ (t j) = (t j)^(n+1) :=
    act _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)
  have dual (i j : J) : conj (S j i) = S (fusionDualClass ℂ j) i := by
    change conj ((R).sMatrix ℂ j i / D) = (R).sMatrix ℂ (fusionDualClass ℂ j) i / D
    rw [sMatrix_dual_left,map_div₀]
    simp only [map_sum,map_pow,sphericalDimension_real p hs]
  have tr (i : J) (m : ℕ) : q i x.rep m 1 =
      ∑ j : J, conj (S j i) * ((t j)^(m+1) * (f j : ℂ)) := by
    rw [centerWindingOneFormula p hs (R) (centerBraidingTwist_induced p)]
    rfl
  have send : σ (q b x.rep 0 1) = ε b * q (π b) x.rep n 1 := by
    rw [tr,tr,map_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : B x j = 0
    · simp [val,hj]
    rw [dual,dual,zero_add,pow_one,map_mul,map_mul,power j hj,col,map_natCast,mul_assoc]
  have start : q b x.rep 0 1 = (B x b : ℂ) * (t b)⁻¹ := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,generalizedIndicator_degree_one,pow_one,← val]
  let A := (generalizedRotationUnit p (R) (centerBraidingTwist_induced p) (π b) x.rep n).val
  have per : A^(n+1) = (t (π b))⁻¹ • 1 := by
    rw [show A = _ from generalizedRotationUnit_val p (R) (centerBraidingTwist_induced p) (π b) x.rep n]
    exact generalizedRotationLinear_pow_simple p (R) (centerBraidingTwist_induced p) (π b) x.rep n
  refine signed_prime_phase A prime (inv_ne_zero (centerTwistScalar_ne_zero (R) (π b))) per
    (a := (σ (t b))⁻¹) ?_ (sign b) ?_
  · intro hb
    rw [inv_pow,← gal,← map_pow,← power b hb]
  rw [start,map_mul,map_natCast,map_inv₀] at send
  rw [show LinearMap.trace ℂ _ A = q (π b) x.rep n 1 by rw [generalizedIndicator,zpow_one],
    mul_assoc,send,← mul_assoc,← pow_two,sq_eq_one_iff.mpr (sign b),one_mul]

theorem local_prime_transport {N m : ℕ} (pos : 0 < N) (prime : m.Prime) (cop : N.Coprime m) :
    ∃ (π : Equiv.Perm J) (ε : J → ℂ), (∀ b, ε b = 1 ∨ ε b = -1) ∧
      ∀ x : I, (∀ z ∈ spectrum p hs x, z^N = 1) →
        ∀ b : J, (B x b ≠ 0 → t (π b) = (t b)^(m*m)) ∧
        ∃ k : ℕ, Module.finrank ℂ ((π b).rep.1 ⟶ tensorPowerObject x.rep m) =
          (if ε b = 1 then B x b else (m-1) * B x b) + m*k := by
  obtain ⟨σ,pow⟩ := CyclotomicProjection.power_automorphism pos cop
  obtain ⟨π,ε,sign,move,rank⟩ := prime_transport p hs σ.toRingEquiv
  refine ⟨π,ε,sign,fun x roots b => ⟨fun h => ?_,rank x m prime (fun z hz => pow z (roots z hz)) b⟩⟩
  have e := pow (t b) (roots _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
  rw [move]
  change σ (σ (t b)) = _
  rw [e,map_pow,e,pow_mul]

end CatLib.Frobenius.Tower
