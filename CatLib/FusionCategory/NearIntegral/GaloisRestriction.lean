/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:47:07 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.PointedCodegree
public import CatLib.FusionCategory.Center.DualCodegreeColumns

/-! # The Galois constituent of induction and its exceptional multiplicity -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
include h

omit [Fintype (SimpleClass (Center C))] in
theorem galois_restriction_mass (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (ne : σ x ≠ x) (swap : σ x + x = (κ : ℂ))
    (b : L) (v : vacuum b ≠ 0) (d : pivotalDimension ℂ p b.rep.1 = G / σ G) :
    of b.rep.1 = 1 + (coeff b ρ : ℤ) • of ρ.rep ∧ coeff b ρ ≠ 0 ∧
      N * (coeff b ρ : ℤ) = κ := by
  have nz := (_root_.map_ne_zero σ).mpr (sphericalGlobalDimension_ne_zero p hs)
  have prod : x * σ x = -(N : ℂ) := by
    linear_combination x * swap - h.pivotal_quadratic p
  have a : (N : ℂ) * pivotalDimension ℂ p b.rep.1 = N + κ * x := by
    rw [d,h.pivotal_global,map_add,map_intCast,map_pow]
    rw [h.pivotal_global,map_add,map_intCast,map_pow] at nz
    rw [← h.pivotal_quadratic, ← mul_div_assoc, div_eq_iff nz]
    linear_combination -(x * σ x - N) * prod
  let m := ∑ i ∈ univ.erase ρ, coeff b i * fusionMultiplicity ℂ i.rep ρ.rep ρ.rep
  have f : pivotalDimension ℂ p b.rep.1 = (m : ℂ) + (coeff b ρ : ℂ) * x := by
    rw [pivotalDimension_sum_simples,← sum_erase_add _ _ (mem_univ ρ)]
    unfold m
    rw [Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have t := (mem_erase.mp hi).1
    simp [h.pivotal_dimension p t,h.fusion_natural t,coeff]
  rw [f] at a
  have t := congrArg σ a
  simp only [map_add,map_mul,map_intCast,map_natCast] at t
  have bρ : (N : ℂ) * coeff b ρ = κ := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination t - a
  have cm : m = 1 := by
    have e : (m : ℂ) = 1 := by
      apply mul_left_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast h.mass_positive.ne')
      linear_combination a - x * bρ
    exact_mod_cast e
  have hu : (u) ≠ ρ := by
    obtain ⟨S,mem⟩ := h
    exact (mem _).mp S.unit
  have ui := mem_erase.mpr ⟨hu,mem_univ _⟩
  unfold m at cm
  rw [← sum_erase_add _ _ ui] at cm
  have pos (i : I) (t : i ≠ ρ) : 0 < fusionMultiplicity ℂ i.rep ρ.rep ρ.rep := by
    have q := fusionFPDim_rep_pos ℂ i
    rw [h.fusion_natural t] at q
    exact_mod_cast q
  have c : 0 < coeff b (u) := Nat.pos_of_ne_zero v
  have l := Nat.le_of_dvd (Nat.mul_pos c (pos _ hu)) (dvd_mul_right (coeff b (u)) _)
  have cu : coeff b (u) = 1 := by omega
  constructor
  · rw [of_eq_sum_simples ℂ]
    change ∑ j : I, (coeff b j : ℤ) • of j.rep = _
    rw [← sum_erase_add _ _ (mem_univ ρ),← sum_erase_add _ _ ui,cu,
      of_iso (fusionUnitClassRepIso ℂ),of_unit,sum_eq_zero]
    · simp
    intro i hi
    have z : ∑ j ∈ (univ.erase ρ).erase (u), coeff b j * fusionMultiplicity ℂ j.rep ρ.rep ρ.rep = 0 := by omega
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp z i hi
    have eq := (mul_eq_zero.mp e).resolve_right (pos _ (mem_erase.mp (mem_erase.mp hi).2).1).ne'
    simp [eq]
  · refine ⟨?_,by exact_mod_cast bρ⟩
    intro z
    rw [z,Nat.cast_zero,mul_zero] at bρ
    have k : κ = 0 := by exact_mod_cast bρ.symm
    apply irr
    refine ⟨2*N,?_⟩
    rw [h.global_real,h.fp_square,k,Nat.cast_zero,zero_mul,add_zero,Int.cast_mul,Int.cast_ofNat,two_mul]

omit [Fintype (SimpleClass (Center C))] in
theorem galois_restriction (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (ne : σ x ≠ x) (swap : σ x + x = (κ : ℂ))
    (b : L) (v : vacuum b ≠ 0) (d : pivotalDimension ℂ p b.rep.1 = G / σ G) :
    of b.rep.1 = 1 + (coeff b ρ : ℤ) • of ρ.rep ∧ coeff b ρ ≠ 0 := by
  obtain ⟨f,m,_⟩ := h.galois_restriction_mass p hs irr σ ne swap b v d
  exact ⟨f,m⟩

end CatLib.IsNearIntegralAt
