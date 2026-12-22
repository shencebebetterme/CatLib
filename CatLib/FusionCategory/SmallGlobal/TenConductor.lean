/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:25:42 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Ramification
public import CatLib.NumberTheory.EvenConductor

/-! # Conductors of spherical characters at dimension ten -/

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


attribute [local instance] centerRigid

include hs in
theorem ten_conductor (dim : (∑ i, d i ^ 2) = (10:ℂ)) :
    ∃ a b : ℕ, field P ≤ indicatorValueField ℂ (2^(a+1)*5^(b+1)) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let r := ribbonCenterOfSpherical ℂ P hs
  have val : (∑ i, d i ^ 2) = ((10:ℕ):ℂ) := by simpa
  have dv : ∃ m : ℕ, ribbonTwistLevel r ∣ 10^m := by
    apply (Nat.exists_dvd_pow_iff (ribbonTwistLevel_pos r).ne' (by decide : 10 ≠ 0)).mpr
    intro q hq
    obtain ⟨hp,h,_⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hp,prime_dvd_dimension P hs val hp h,by decide⟩
  obtain ⟨m,hm⟩ := dv
  refine ⟨m,m,adjoin_le_iff.mpr ?_⟩
  have mul : ribbonTwistLevel r ∣ 2^(m+1)*5^(m+1) := by
    rw [← mul_pow]
    exact hm.trans (pow_dvd_pow _ (by omega))
  rintro x ⟨i,rfl⟩
  exact pivotalDimension_mem_twistLevelField P hs r (centerBraidingTwist_induced P)
    ((ribbonTwistLevel_dvd_iff r _).mp mul) _

include hs in
theorem ten_involution (four : Module.finrank ℚ (field P) = 4) {a b : ℕ}
    (le : field P ≤ indicatorValueField ℂ (2^(a+1)*5^(b+1))) :
    ∃ τ : ℂ ≃ₐ[ℚ] ℂ, (∃ i, τ (d i) ≠ d i) ∧
      ∀ i, τ (τ (d i)) = d i ∧ IsIntegral ℤ ((d i-τ (d i))/2) := by
  induction a with
  | zero =>
    have real : ∀ x ∈ field P, conj x = x := by
      have eq : (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (field P).val = (field P).val := by
        apply adjoin_algHom_ext ℚ
        rintro x ⟨i,rfl⟩
        exact sphericalDimension_real P hs _
      exact fun x hx => DFunLike.congr_fun eq (⟨x,hx⟩ : field P)
    have lb : 5 ≤ 5^(b+1) := Nat.le_self_pow (by omega) _
    rw [pow_one] at le
    have div := twice_real_degree_dvd_totient (field P) (by omega) le real
    rw [four,Nat.totient_mul (show Nat.Coprime 2 (5^(b+1)) from
      (by decide : Nat.Coprime 2 5).pow_right _),Nat.totient_prime_pow_succ (by decide : Nat.Prime 5),
      Nat.totient_prime Nat.prime_two] at div
    have odd : Odd (5^b : ℕ) := (show Odd (5:ℕ) from ⟨2,rfl⟩).pow
    obtain ⟨k,hk⟩ := odd
    omega
  | succ a ih =>
    let m := 2^(a+1)*5^(b+1)
    have even : 2 ∣ m := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    obtain ⟨τ,t⟩ := CyclotomicProjection.even_conductor (by unfold m; positivity) even
    rw [show 2^(a+1+1)*5^(b+1) = 2*m by unfold m;ring] at le
    have h (i : L) := t _ (le (mem P i)) (pivotalDimension_isIntegral ℂ P _)
    by_cases e : ∃ i, τ (d i) ≠ d i
    · exact ⟨τ,e,fun i => ⟨(h i).1,(h i).2.1⟩⟩
    push Not at e
    refine ih (adjoin_le_iff.mpr ?_)
    rintro x ⟨i,rfl⟩
    have avg := (h i).2.2
    rwa [e i,show (d i+d i)/2=d i by ring] at avg

include hs in
theorem ten_degree (dim : (∑ i, d i ^ 2) = (10:ℂ)) (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Module.finrank ℚ (field P) = 2 ∨ Module.finrank ℚ (field P) = 4 := by
  obtain ⟨a,b,le⟩ := ten_conductor P hs dim
  have deg := indicatorValueField_degree (by positivity : 0 < 2^(a+1)*5^(b+1))
  let : FiniteDimensional ℚ (indicatorValueField ℂ (2^(a+1)*5^(b+1))) :=
    FiniteDimensional.of_finrank_pos (by rw [deg];exact Nat.totient_pos.mpr (by positivity))
  have div := finrank_dvd_of_le_right le
  rw [deg,Nat.totient_mul (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _),
    Nat.totient_prime_pow_succ Nat.prime_two,Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)] at div
  have nd : ¬ 3 ∣ Module.finrank ℚ (field P) := by
    intro h
    have cop : Nat.Coprime 3 (2^a*(2-1)*(5^b*(5-1))) :=
      (((by decide : Nat.Coprime 3 2).pow_right a).mul_right (by decide)).mul_right
        (((by decide : Nat.Coprime 3 5).pow_right b).mul_right (by decide))
    exact Nat.prime_three.not_dvd_one (by rw [← cop.gcd_eq_one];exact Nat.dvd_gcd (dvd_refl _) (h.trans div))
  obtain ⟨lo,dv,hi⟩ := bounds P hs (by decide : 0 < 10) (by simpa) nw
  have u := Nat.le_of_dvd (Module.finrank_pos (R := ℚ) (M := field P)) dv
  have top : degree F ≤ 4 := by omega
  interval_cases degree F <;> omega

end CatLib.SmallGlobal
