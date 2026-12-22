/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:43:41 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Ramification
public import CatLib.NumberTheory.PrimePowerTrace

/-! # Cubic characters in spherical dimension nine -/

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
local notation "E" => field P →ₐ[ℚ] ℂ
variable (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (9:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
include hs dim nw

attribute [local instance] centerRigid

theorem nine_field :
    degree F = 3 ∧ Module.finrank ℚ (field P) = 3 ∧
    ∃ n : ℕ, field P ≤ indicatorValueField ℂ (3^(n+1)) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨n,e⟩ := prime_power_exponent P hs Nat.prime_three (b := 2) (by norm_num; exact dim)
  let r := ribbonCenterOfSpherical ℂ P hs
  have dv : ribbonTwistLevel r ∣ 3^(n+1) := e.dvd.trans (pow_dvd_pow _ (by omega))
  have le : field P ≤ indicatorValueField ℂ (3^(n+1)) := by
    apply adjoin_le_iff.mpr
    rintro x ⟨i,rfl⟩
    exact pivotalDimension_mem_twistLevelField P hs r (centerBraidingTwist_induced P)
      ((ribbonTwistLevel_dvd_iff r _).mp dv) _
  have real : ∀ x ∈ field P, conj x = x := by
    have eq : (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (field P).val = (field P).val := by
      apply adjoin_algHom_ext ℚ
      rintro x ⟨i,rfl⟩
      exact sphericalDimension_real P hs _
    exact fun x hx => DFunLike.congr_fun eq (⟨x,hx⟩ : field P)
  have lt : 2 < 3^(n+1) := lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_self_pow (by omega) _)
  have div := twice_real_degree_dvd_totient (field P) lt le real
  rw [Nat.totient_prime_pow_succ Nat.prime_three,show 3-1 = (2:ℕ) from rfl,mul_comm (3^n),
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at div
  obtain ⟨a,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp div
  obtain ⟨lo,dv,hi⟩ := bounds P hs (by decide : 0 < 9) (by simpa) nw
  have u := Nat.le_of_dvd (Module.finrank_pos (R := ℚ) (M := field P)) dv
  have : a < 2 := by
    by_contra! h
    have : 3^2 ≤ 3^a := Nat.pow_le_pow_right (by decide) h
    omega
  have three : Module.finrank ℚ (field P) = 3 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
    · rw [pow_zero] at eq
      omega
    exact eq.trans (pow_one _)
  rw [three] at dv
  exact ⟨((Nat.dvd_prime Nat.prime_three).mp dv).resolve_left (by omega),three,n,le⟩

theorem nine_trace (σ : (field P →ₐ[ℚ] ℂ) → ℂ ≃ₐ[ℚ] ℂ)
    (ext : ∀ (j : E) (x : field P), σ j x = j x)
    {x : ℂ} (hx : x ∈ field P) (int : IsIntegral ℤ x) :
    ∃ a : ℤ, ∑ j, σ j x = 3 * a := by
  obtain ⟨_,three,n,le⟩ := nine_field P hs dim nw
  let z : field P := ⟨x,hx⟩
  have iz : IsIntegral ℤ z := (isIntegral_algebraMap_iff (B := ℂ)).mp int
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace («L» := ℚ) iz)
  have eq : ∑ j, σ j x = (m:ℂ) := by
    have he (j : E) : σ j x = j z := ext j z
    simp_rw [he]
    rw [← trace_eq_sum_embeddings,← hm]
    simp
  have root := stdAddChar_one_primitive (3^(n+1))
  rw [indicatorValueField_eq_adjoin_root root] at le
  obtain ⟨a,ha⟩ := prime_power_sum_dvd Nat.prime_three root (le hx) int σ
    (by rw [AlgHom.card,three]) eq
  exact ⟨a,by rw [eq,ha]; norm_num⟩

end CatLib.SmallGlobal
