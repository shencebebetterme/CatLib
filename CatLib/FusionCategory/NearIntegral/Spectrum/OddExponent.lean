/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:39:48 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.OddIndicator
public import CatLib.FusionCategory.Dimension.PrimeExponent
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Odd exceptional multiplicity forces κ = N in irrational global dimension -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 215000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ


namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
include W h

local notation "T" => twistScalar ℂ (r)
local notation "J" => fun i : L => 2*B i-m*A i
local notation "R" => (x-W.σ x)
local notation "Q" => (N*(m^2*N+4) : ℤ)


omit [Fintype (SimpleClass (Center C))] in
theorem dimension_norm : G * W.σ G = (N:ℂ) * (Q:ℂ) := by
  rw [← W.radical_square,h.pivotal_global,map_add,map_intCast,map_pow]
  linear_combination (x * W.σ x + (N:ℂ)) * W.prod

theorem prime_exponent_divides {q : ℕ} (prime : q.Prime)
    (dv : q ∣ ribbonTwistLevel (r)) : (q:ℤ) ∣ N * Q := by
  change q ∣ frobeniusSchurExponent p W.hs at dv
  refine Codegree.prime_dvd_dimension_multiple p W.hs («n»:=N*Q) ?_ prime dv
  have gi : IsIntegral ℤ G := (sphericalDimensionInteger p).property
  refine ⟨⟨W.σ G,gi.map W.σ.toRingEquiv.toRingHom.toIntAlgHom⟩,?_⟩
  apply Subtype.ext
  change (((N * Q : ℤ) : integralClosure ℤ ℂ) : ℂ) = G * W.σ G
  rw [W.dimension_norm h]
  exact (map_intCast (integralClosure ℤ ℂ).val (N*Q)).trans (Int.cast_mul _ _)

theorem odd_level (odd : Odd (κ:ℤ)) : Odd (ribbonTwistLevel (r)) := by
  rw [W.k] at odd
  obtain ⟨om,on'⟩ := Int.odd_mul.mp odd
  have oq : Odd (N*Q) := on'.mul (on'.mul ((((om.pow («n»:=2)).mul on')).add_even (by decide)))
  exact Nat.not_even_iff_odd.mp fun e =>
    (Int.not_even_iff_odd.mpr oq) (even_iff_two_dvd.mpr (W.prime_exponent_divides h Nat.prime_two
      (even_iff_two_dvd.mp e)))

theorem second_eq_first_square (odd : Odd (κ:ℤ)) :
    (∑ i : L, T i ^ 2 * (J i : ℂ)^2)^2 = (∑ i : L, T i * (J i : ℂ)^2)^2 := by
  obtain ⟨τ,t⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos (r))
    (Nat.coprime_two_right.mpr (W.odd_level h odd))
  have same (i : L) : τ (T i) = T i ^ 2 := t _ ((ribbonTwistLevel_dvd_iff (r) _).mp
    (dvd_refl _) i)
  have fixed : τ ((∑ i : L, T i * (J i : ℂ)^2)^2) = (∑ i : L, T i * (J i : ℂ)^2)^2 := by
    rw [(W.twist_first h).2,mul_pow,W.radical_square]
    simp only [map_mul,map_pow,map_intCast,map_neg,map_ofNat]
  simpa only [map_pow,map_sum,map_mul,map_intCast,same] using fixed

theorem odd_parameter (odd : Odd (κ:ℤ)) : m = 1 ∧ secondIndicator p ρ.rep = 1 := by
  have on' := (Int.odd_mul.mp (W.k ▸ odd : Odd (m*N))).2
  have two := (W.twist_second h).2
  rw [h.ordinary_indicator p on'] at two
  have eq := W.second_eq_first_square h odd
  rw [two,(W.twist_first h).2,mul_pow _ ((x-W.σ x)),mul_pow (-2*(m:ℂ))] at eq
  have e := mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm W.ne))) eq
  have sd : fusionDualClass ℂ ρ = ρ := h.basedRing.selfDual
  have iso : ρ.rep ≅ (ρ.repᘁ : C) := eqToIso (congrArg SimpleClass.rep sd.symm) ≪≫
    @SimpleClass.repOfIso _ _ _ (ρ.repᘁ : C) (simple_rightDual ℂ ρ.rep)
  rcases secondIndicator_selfDual p _ iso with s|s
  · rw [s] at e ⊢
    have a : (m:ℂ) = 1 := by linear_combination -e / 16
    exact ⟨by exact_mod_cast a,rfl⟩
  rw [s] at e
  have a : (m:ℂ) = -1 := by linear_combination e / 16
  have b : m = -1 := by exact_mod_cast a
  have := W.mp
  omega

end Column
end Spectrum

include h

omit [Fintype (SimpleClass (Center C))] in
/-- No squarefreeness assumption is needed for the parameter or the sign. -/
theorem odd_multiplicity (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (odd : Odd (κ:ℤ)) :
    (κ:ℤ) = N ∧ ∀ s : PivotalStructure C, s.IsSpherical → secondIndicator s ρ.rep = 1 := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨m,hm⟩ := h.mass_dvd_kappa irr
  have eq (s : PivotalStructure C) (hs : s.IsSpherical) : m = 1 ∧ secondIndicator s ρ.rep = 1 := by
    obtain ⟨z,⟨W⟩⟩ := Spectrum.exists_column h hs irr (m:=m) (hm.trans (mul_comm _ _))
    exact W.odd_parameter h odd
  obtain ⟨s,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  exact ⟨by rw [hm,(eq s hs).1,mul_one],fun q t => (eq q t).2⟩

end CatLib.IsNearIntegralAt
