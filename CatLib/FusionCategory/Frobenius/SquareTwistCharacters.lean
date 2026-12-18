/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:53:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTwistField
public import CatLib.FusionCategory.Frobenius.GeneratorSquareField
public import CatLib.Modular.FusionTraceInteger

/-! # Integral character ratios from two squared twists

The character-weighted second moment is a trace of an involution.
If the squared twists lie on a chord missing the origin, every real
character takes an integer multiple of the spherical dimension at
a self-dual simple. This applies to every conjugate of the pivotal
character as well as to the Perron character.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)

theorem second_character_line (i : SimpleClass C) (χ : GrothendieckRing C →+* ℂ)
    (real : ∀ X : C, conj (χ (GrothendieckRing.of X)) = χ (GrothendieckRing.of X))
    {P L : ℂ} (line : ∀ z ∈ spectrum p hs i, z ^ 2 + P * conj (z ^ 2) = L) :
    ∃ k : ℤ, (1 + P) * (k : ℂ) = L * χ (GrothendieckRing.of i.rep) := by
  let z := twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs)
  let w (j : J) := χ (GrothendieckRing.of j.rep.1) / dualCodegree χ * (B i j : ℂ)
  have realW (j : J) : conj (w j) = w j := by
    simp only [w,dualCodegree,map_mul,map_sum,map_div₀,real,map_natCast]
  obtain ⟨b,_,sq,tr⟩ := character_moment p hs i χ 1
  let T := (generalizedRotationUnit p (ribbonCenterOfSpherical ℂ p hs)
    (centerBraidingTwist_induced p) b i.rep 1).val
  have invol : Function.Involutive T := by
    intro v
    change (T*T) v = v
    rw [← pow_two,show T ^ 2 = 1 from sq,Module.End.one_apply]
  obtain ⟨k,hk⟩ := BraidedFusionTrace.trace_int_of_involutive ℂ T invol
  have val : (k : ℂ) = ∑ j, w j * z j ^ 2 := by
    rw [hk]
    exact tr.trans (Finset.sum_congr rfl fun j _ => congrArg (· * z j ^ 2) (realW j))
  have inv : (k : ℂ) = ∑ j, w j * conj (z j ^ 2) := by
    simpa only [map_intCast,map_sum,map_mul,realW] using congrArg (starRingEnd ℂ) val
  refine ⟨k,?_⟩
  rw [add_mul,one_mul,show P * (k : ℂ) = _ from congrArg (P * ·) inv,val,← character_mass i χ,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : B i j = 0
  · simp [w,h]
  have eq := line (z j) (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
  change _ = L * w j
  linear_combination w j * eq

private theorem fixed_square {d : ℂ} (nz : d ≠ 0)
    (ratio : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ n : ℤ, σ d = n * d)
    (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (d ^ 2) = d ^ 2 := by
  obtain ⟨n,hn⟩ := ratio σ
  obtain ⟨m,hm⟩ := ratio σ.symm
  have eq := congrArg σ hm
  rw [AlgEquiv.apply_symm_apply,map_mul,map_intCast,hn,← mul_assoc] at eq
  have one : m * n = 1 := by
    have e : (m : ℂ) * n = 1 := (mul_left_inj' nz).mp (eq.symm.trans (one_mul d).symm)
    exact_mod_cast e
  have sign := Int.isUnit_iff.mp (isUnit_of_dvd_one (show n ∣ 1 from ⟨m,by rw [mul_comm,one]⟩))
  rw [map_pow,hn,mul_pow]
  rcases sign with e|e <;> simp [e]

theorem weak_of_second_line (i : SimpleClass C) (gen : IsTensorGenerator i.rep)
    {P L : ℂ} (nonzero : L ≠ 0)
    (line : ∀ z ∈ spectrum p hs i, z ^ 2 + P * conj (z ^ 2) = L)
    (sign : 1 + P = L * pivotalDimension ℂ p i.rep ∨
      1 + P = -(L * pivotalDimension ℂ p i.rep)) :
    IsWeaklyIntegralFusion (C := C) ℂ := by
  let d := pivotalDimension ℂ p i.rep
  have ratio (χ : GrothendieckRing C →+* ℂ)
      (real : ∀ X : C, conj (χ (GrothendieckRing.of X)) = χ (GrothendieckRing.of X)) :
      ∃ n : ℤ, χ (GrothendieckRing.of i.rep) = n * d := by
    obtain ⟨k,hk⟩ := second_character_line p hs i χ real line
    rcases sign with eq|eq
    · refine ⟨k,(mul_right_inj' nonzero).mp ?_⟩
      rw [← hk,eq]
      unfold d
      ring
    · refine ⟨-k,(mul_right_inj' nonzero).mp ?_⟩
      rw [← hk,eq,Int.cast_neg]
      unfold d
      ring
  obtain ⟨k,hk⟩ := ratio (Complex.ofRealHom.comp (fusionFPCharacter ℂ)) (fun X =>
    Complex.conj_ofReal _)
  change (fusionFPCharacter ℂ (GrothendieckRing.of i.rep) : ℂ) = k * d at hk
  rw [fusionFPCharacter_of] at hk
  have nz : d ≠ 0 := by
    intro h
    rw [h,mul_zero] at hk
    exact (fusionFPDim_simple_character.1 i).ne' (Complex.ofReal_eq_zero.mp hk)
  have all (σ : ℂ ≃ₐ[ℚ] ℂ) : ∃ n : ℤ, σ d = n * d := by
    obtain ⟨n,hn⟩ := ratio (σ.toRingHom.comp (pivotalCharacter p)) (fun X => by
        simp only [RingHom.comp_apply,pivotalCharacter_of]
        exact sphericalDimension_galois_real p hs σ X)
    rw [RingHom.comp_apply,pivotalCharacter_of] at hn
    exact ⟨n,hn⟩
  apply gen.weaklyIntegral_of_fixed_square ℂ
  intro σ
  rw [hk,mul_pow,map_mul,map_pow σ (k : ℂ),map_intCast,fixed_square nz all σ]

end CatLib.Frobenius.Tower
