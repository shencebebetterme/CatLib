/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:03:57 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Divisibility
public import CatLib.FusionCategory.Center.CharacterDescent
public import CatLib.FusionCategory.Center.RestrictionExtension

/-! # Codegrees of the one-dimensional characters with pointed complement -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
    (pt : ∀ i : SimpleClass C, i ≠ ρ → IsTensorInvertible i.rep)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "V" => averageUnit (C := C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep
set_option backward.isDefEq.respectTransparency false

include h pt

theorem ordinary_one {i : I} (hi : i ≠ ρ) :
    fusionMultiplicity ℂ i.rep ρ.rep ρ.rep = 1 := by
  exact_mod_cast (h.fusion_natural hi).symm.trans (fusionFPDim_rep_of_invertible ℂ i (pt i hi))

theorem pointed_average (χ : GrothendieckRing C →+* ℂ) :
    χ (V) = (N : ℂ) + χ (of ρ.rep) ^ 2 := by
  have sd : fusionDualClass ℂ ρ = ρ := h.basedRing.selfDual
  let e : (ρ.repᘁ : C) ≅ ρ.rep :=
    (@SimpleClass.repOfIso _ _ _ (ρ.repᘁ) (simple_rightDual ℂ ρ.rep)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep sd)
  rw [averageUnit_eq_sum,map_sum,← sum_erase_add _ _ (mem_univ ρ),Int.cast_sum,
    of_iso e,map_mul,sq]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  obtain ⟨_,c⟩ := (pt i ne).pairing_isIso (i.repᘁ : C)
  rw [← of_tensor,← of_iso (asIso (η_ i.rep (i.repᘁ : C))),of_unit,map_one]
  simp [h.ordinary_one pt ne]

theorem pointed_character_root (χ : GrothendieckRing C →+* ℂ) (ne : χ (of ρ.rep) ≠ 0) :
    χ (of ρ.rep) ^ 2 = (N : ℂ) + κ * χ (of ρ.rep) := by
  have ev (i : I) (hi : i ≠ ρ) : χ (of i.rep) = (fusionFPDim ℂ i.rep : ℂ) := by
    rw [fusionFPDim_rep_of_invertible ℂ i (pt i hi),Complex.ofReal_one]
    apply mul_right_cancel₀ ne
    rw [one_mul,← map_mul,← of_tensor,of_eq_sum_simples ℂ,map_sum,sum_eq_single ρ]
    · change χ ((fusionMultiplicity ℂ i.rep ρ.rep ρ.rep : ℤ) • of ρ.rep) = _
      rw [h.ordinary_one pt hi,Nat.cast_one,one_smul]
    · intro j _ hj
      change χ ((fusionMultiplicity ℂ i.rep ρ.rep j.rep : ℤ) • of j.rep) = _
      simp [h.no_other_constituent hi hj]
    · simp
  rw [sq,← map_mul,← of_tensor,of_eq_sum_simples ℂ,map_sum]
  simpa only [zsmul_eq_mul,map_mul,map_intCast,map_natCast,Int.cast_natCast,fusionMultiplicity] using
    h.square_sum (fun i => χ (of i.rep)) ev


theorem pointed_row_dimension (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (χ : GrothendieckRing C →+* ℂ) (a b : ℕ)
    (eq : χ (V) * ((a : ℂ) + b * x) = N + x ^ 2) : a ≤ 2 := by
  obtain ⟨σ,ne,_⟩ := h.swap_roots p irr
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast h.mass_positive.ne'
  have compare (m l : ℕ) (w : (N : ℂ) * (a + (b : ℂ) * x) = m * (N : ℂ) + l * x) :
      a = m := by
    have z := congrArg σ w
    simp only [map_mul,map_add,map_intCast,map_natCast] at z
    have t : (N : ℂ) * b = l := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination z - w
    have s : (a : ℂ) = m := by
      apply mul_left_cancel₀ nz
      linear_combination w - x * t
    exact_mod_cast s
  rw [h.pointed_average pt χ] at eq
  by_cases e : χ (of ρ.rep) = 0
  · rw [e,zero_pow (by decide : 2 ≠ 0),add_zero] at eq
    have t := compare 2 κ (by rw [Nat.cast_ofNat]; linear_combination eq + h.pivotal_quadratic p)
    exact t.le
  have q := h.pointed_character_root pt χ e
  have y : χ (of ρ.rep) = x ∨ χ (of ρ.rep) + x = (κ : ℂ) := by
    rw [← sub_eq_zero,← sub_eq_zero (a := χ (of ρ.rep) + x),← mul_eq_zero]
    linear_combination q - h.pivotal_quadratic p
  have s := compare 1 (if χ (of ρ.rep) = x then 0 else κ) (by
    by_cases r : χ (of ρ.rep) = x
    · rw [ite_eq_left r]
      rw [r] at eq
      have nz' := sphericalGlobalDimension_ne_zero p hs
      rw [h.pivotal_global] at nz'
      rw [mul_left_cancel₀ nz' (eq.trans (mul_one _).symm)]
      simp
    rw [ite_eq_right r]
    have prod : χ (of ρ.rep) * x = -(N : ℂ) := by
      linear_combination x * y.resolve_left r - h.pivotal_quadratic p
    have den : (N : ℂ) + χ (of ρ.rep) ^ 2 ≠ 0 := by
      intro v
      have t : χ (of ρ.rep) * (χ (of ρ.rep) - x) = 0 := by linear_combination v - prod
      exact r (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left e))
    rw [Nat.cast_one,one_mul,← h.pivotal_quadratic p]
    apply mul_left_cancel₀ den
    linear_combination (N : ℂ) * eq - (χ (of ρ.rep) * x - N) * prod)
  omega

end CatLib.IsNearIntegralAt
