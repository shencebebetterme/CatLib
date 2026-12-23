/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:35:02 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Odd.Pairs
public import CatLib.FusionCategory.Center.MultiplicityFree
public import CatLib.FusionRing.Grading.PrimePower
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.FusionCategory.Center.SphericalModularity

/-! # Paired summands and integer codegrees in odd dimension -/

@[expose] public section
noncomputable section
namespace CatLib.OddDimension
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "v" => fusionUnitClass (C:=Center C) ℂ

open FusionCenter.Restriction ModularDimension
namespace Data
variable (D : Data C) [Fintype (SimpleClass (Center C))]
local notation "R" => ribbonCenterOfSpherical ℂ D.p D.hs

theorem divides (b : L) : D.center.d b ∣ D.mass := by
  have a : (∑ i : L, ribbonSimpleDimension (R) i ^ 2) = (D.mass : ℂ)^2 := by
    simp_rw [← ribbonTrace_id_eq_ribbonSimpleDimension,D.center_dim]
    exact_mod_cast D.center_mass
  have t := ribbonCodegree_isIntegral (R) (centerRibbon_isModular D.p D.hs) b
  rw [a,← ribbonTrace_id_eq_ribbonSimpleDimension,D.center_dim,← div_pow] at t
  have h := D.center.odd_simple b
  exact dvd_of_integral_natCast_div (K:=ℂ) (by obtain ⟨k,w⟩ := h; omega)
    (IsIntegral.of_pow (by decide : 0 < 2) t)

omit [Fintype (SimpleClass (Center C))] in
theorem dual_vacuum (b : L) : vacuum (fusionDualClass ℂ b) = vacuum b := by
  rw [vacuum_eq,vacuum_eq]
  let e : (fusionDualClass ℂ b).rep ≅ (b.repᘁ : Center C) :=
    @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ b.rep)
  exact (Linear.homCongr ℂ unitRightDual.symm ((Center.forget C).mapIso e)).finrank_eq.trans
    (rightDual_hom_finrank ℂ (𝟙_ C) b.rep.1)

theorem vacuum_mass : (∑ b : L, vacuum b * D.center.d b) = D.mass := by
  have val := first_moment D.p D.hs (R) (centerBraidingTwist_induced D.p) (u)
  rw [ite_eq_left rfl,D.global] at val
  have e : ∑ b : L, (vacuum b : ℂ) * (D.center.d b : ℂ) = (D.mass : ℂ) := by
    refine Eq.trans (sum_congr rfl fun b _ => ?_) val
    dsimp only
    rw [D.center_dim,mul_comm (coeff b (u) : ℂ)]
    change _ = twistScalar ℂ (R) b * (vacuum b : ℂ) * (D.center.d b : ℂ)
    rw [twist_fixed D.p (R) (centerBraidingTwist_induced D.p)]
  exact_mod_cast e

theorem paired_mass :
    D.mass = 2*(∑ b ∈ pairs (Center C), vacuum b * D.center.d b) + 1 := by
  have p := D.center.pair_sum (fun b => vacuum b * D.center.d b)
    (by intro i; rw [dual_vacuum,D.center.dual])
  rw [D.vacuum_mass,vacuum_unit,d_unit,one_mul] at p
  exact p

include D in
theorem paired_rank : Nat.card I = 2*(∑ b ∈ pairs (Center C), vacuum b ^ 2) + 1 := by
  have p := D.center.pair_sum (fun b => vacuum b ^ 2) (by intro i; rw [dual_vacuum])
  simp only [sq,vacuum_norm,vacuum_unit,one_mul] at p
  simpa [sq] using p

include D in
theorem repeated (bad : ¬ IsMulCommutative (GrothendieckRing C)) :
    ∃ b ∈ pairs (Center C), 1 < vacuum b := by
  rw [InducedUnit.commutative_iff_multiplicity_free D.p] at bad
  push Not at bad
  obtain ⟨b,h⟩ := bad
  rw [vacuum_induction] at h
  have ne : b ≠ v := by intro e; rw [e,vacuum_unit] at h; omega
  have q := (Fintype.equivFin _).injective.ne (D.center.nonselfdual b ne)
  rcases lt_or_gt_of_ne q with lt|lt
  · refine ⟨fusionDualClass ℂ b,mem_filter.mpr ⟨mem_univ _,?_⟩,by rwa [dual_vacuum]⟩
    rw [fusionDualClass_involutive]
    exact lt
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,lt⟩,h⟩

end Data
end CatLib.OddDimension
