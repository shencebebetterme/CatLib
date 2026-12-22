/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:11:03 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Places
public import CatLib.FusionCategory.Codegree.SafePrime
public import CatLib.FusionCategory.Dimension.GraphIndex
public import CatLib.NumberTheory.QuadraticIntegerCoordinates
public import CatLib.FusionCategory.Symmetric.Integrality

/-! # Quadratic Perron fields in prime-power spherical dimension -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
open QuadraticCharacter

attribute [local instance] centerRigid

include hs in
theorem prime_power_level {p a : ℕ} (hp : p.Prime)
    (dim : (∑ i, d i ^ 2) = ((p^a:ℕ):ℂ)) :
    ∃ n : ℕ, K ≤ indicatorValueField ℂ (p^(n+1)) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨n,e⟩ := prime_power_exponent P hs hp dim
  let r := ribbonCenterOfSpherical ℂ P hs
  have dv : ribbonTwistLevel r ∣ p^(n+1) := e.dvd.trans (pow_dvd_pow _ (by omega))
  refine ⟨n,adjoin_simple_le_iff.mpr ?_⟩
  exact globalFPDim_mem_sphericalDimensionField P hs (indicatorValueField ℂ (p^(n+1))).toSubfield
    fun i => pivotalDimension_mem_twistLevelField P hs r (centerBraidingTwist_induced P)
      ((ribbonTwistLevel_dvd_iff r _).mp dv) _

theorem perron_house (τ : ℂ ≃+* ℂ) : ‖τ F‖ ≤ D := by
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))]
  simp only [Equiv.refl_apply,Complex.ofReal_sum,Complex.ofReal_pow,map_sum,map_pow]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (FusionCategory.fp_house ℂ i.rep τ.toRatAlgEquiv) _

omit [Fintype (SimpleClass C)] in
theorem radical_dvd {N : ℕ} [NeZero N] (two : Module.finrank ℚ K = 2)
    (le : K ≤ indicatorValueField ℂ N) {m : ℕ} (pos : 0 < m) (sf : Squarefree m)
    (rm : (Real.sqrt m:ℂ) ∈ K) (τ : ℂ ≃+* ℂ)
    (anti : τ (Real.sqrt m:ℂ) = -(Real.sqrt m:ℂ)) :
    m ∣ N := by
  choose σ powσ using fun u : (ZMod N)ˣ => CyclotomicProjection.power_automorphism
    (NeZero.pos N) (ZMod.val_coe_unit_coprime u).symm
  have root := stdAddChar_one_primitive N
  rw [indicatorValueField_eq_adjoin_root root] at le
  obtain ⟨ξ,quad,even,_,act⟩ := quadratic_character_of_cyclotomic two pos rm τ.toRatAlgEquiv
    anti le (fun u => (σ u).toRingEquiv) (fun u => powσ u _ root.pow_eq_one)
  obtain ⟨⟨b,h⟩,_⟩ := quadratic_conductor_arithmetic sf ξ quad even act
  exact dvd_trans (by exact_mod_cast (show (m:ℤ) ∣ ξ.conductor from ⟨b^2,h⟩)) ξ.conductor_dvd_level

include hs in
theorem eight_field (dim : (∑ i, d i ^ 2) = (8:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Module.finrank ℚ K = 2 ∧ ∃ n : ℕ, K ≤ indicatorValueField ℂ (2^(n+1)) := by
  obtain ⟨n,le⟩ := prime_power_level P hs Nat.prime_two (a := 3) (by norm_num; exact dim)
  refine ⟨?_,n,le⟩
  have deg := indicatorValueField_degree (by positivity : 0 < 2^(n+1))
  rw [Nat.totient_prime_pow_succ Nat.prime_two] at deg
  let : FiniteDimensional ℚ (indicatorValueField ℂ (2^(n+1))) :=
    FiniteDimensional.of_finrank_pos (by rw [deg]; simp)
  have div := finrank_dvd_of_le_right le
  rw [deg,show 2-1 = (1:ℕ) from rfl,mul_one] at div
  obtain ⟨a,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  obtain ⟨lo,dv,hi⟩ := bounds P hs (by decide : 0 < 8) (by simpa) nw
  have u := Nat.le_of_dvd (Module.finrank_pos (R := ℚ) (M := field P)) dv
  rw [← degree_finrank (of_perron (C := C)).dn.choose] at eq ⊢
  by_cases h : a < 2
  · interval_cases a <;> norm_num at eq <;> omega
  have : 2^2 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end CatLib.SmallGlobal
