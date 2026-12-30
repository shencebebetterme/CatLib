/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:45:13 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Extreme
public import CatLib.FusionCategory.NearIntegral.Spectrum.Moment

/-! # The cubic moment counts ordinary central lifts -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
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
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
include W


def weight (v : SimpleClass C) (i : L) : ℤ :=
  if coeff i v = 0 then ordinaryMass v i.rep.1 ^ 2 else 0

omit W [Fintype (SimpleClass (Center C))] in
theorem weight_eq (i : L) :
    weight ρ i = if B i = 0 then A i ^ 2 else 0 := by simp [weight]

include h
omit [Fintype (SimpleClass (Center C))] in
theorem pure (i j : L) (s : E i = D j ∨ E i = -D j) (hi : A i = 0) :
    E i = - D i ∧ A j = 0 := by
  have e : E i = - D i := by
    rw [W.decomp_move h,show D i = _ from decomp h p i,hi]
    simp
  refine ⟨e,?_⟩
  rw [e,show D i = _ from decomp h p i,show D j = _ from decomp h p j] at s
  rcases s with pos|neg
  · have w : A j = - A i := (W.independent (b := B j) (c := -A i) (d := - B i) (by
      rw [Int.cast_neg,Int.cast_neg,← pos]; ring)).1
    rw [w,hi,neg_zero]
  · exact (W.independent (neg_inj.mp neg)).1.symm.trans hi

omit [Fintype (SimpleClass (Center C))] in
theorem pair_term (i j : L) (s : E i = D j ∨ E i = -D j)
    (test : 0 < A i → B i = 0 ∨ B j = 0 ∨ B i = B j) :
    E i ^ 3 / D i - E i * D i =
      (D z ^ 3 - D z) * (weight ρ i : ℂ) + ((D z)⁻¹ - D z) * (weight ρ j : ℂ) := by
  have nz := W.nz i
  rw [weight_eq,weight_eq]
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · obtain ⟨w,b⟩ := W.pure h i j s a.symm
    rw [w,← a,b]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),ite_self,Int.cast_zero,mul_zero,add_zero]
    field_simp
    ring
  obtain ⟨e,t⟩ := W.pair_of_pos h i j s a
  have ma : 0 < m*A i := mul_pos W.mp a
  have di : D i = _ := decomp h p i
  rw [W.decomp_move h i,t,← e]
  by_cases b : B i = 0
  · have w : B j = m*A i := by omega
    rw [ite_eq_left b,ite_eq_right (show B j ≠ 0 by omega),di,b,w,Int.cast_zero,
      zero_mul,add_zero,W.dim]
    rw [di,b,Int.cast_zero,zero_mul,add_zero] at nz
    simp only [Int.cast_mul,Int.cast_pow,mul_zero,add_zero]
    field_simp
  rw [ite_eq_right b]
  by_cases c : B j = 0
  · have w : B i = m*A i := by omega
    have ueq : D i = D z * (A i : ℂ) := by
      rw [di,w,Int.cast_mul,W.dim]; ring
    have na : (A i : ℂ) ≠ 0 := by exact_mod_cast a.ne'
    have nl := W.nz z
    rw [ite_eq_left c,ueq,c]
    simp only [Int.cast_zero,zero_mul,mul_zero,add_zero,zero_add,Int.cast_pow]
    field_simp
  have w : B i = B j := by rcases test a with he|he|he <;> omega
  rw [ite_eq_right c,← w,← di]
  simp only [Int.cast_zero,mul_zero,add_zero]
  field_simp
  ring

omit W h [Fintype (SimpleClass (Center C))] in
private theorem fraction (y : ℂ) (ne : y ≠ 0) :
    (y ^ 3 - y) + (y⁻¹ - y) = (y + 1)^2 * (y + y⁻¹ - 2) := by
  field_simp
  ring

omit [Fintype (SimpleClass (Center C))] in
theorem factor :
    (N : ℂ)*((D z ^ 3 - D z) + ((D z)⁻¹ - D z)) = (m : ℂ)^2 * G^2 := by
  have e : D z + (D z)⁻¹ - 2 = (m : ℂ)^2 * N := by
    rw [← W.inverse,W.dim,map_add,map_one,map_mul,map_intCast]
    linear_combination (m : ℂ)*W.swap
  have f : G = N*(D z+1) := by
    have w : (κ : ℂ) = m * (N : ℂ) := by exact_mod_cast W.k
    rw [h.pivotal_global,h.pivotal_quadratic,w,W.dim]
    ring
  rw [f,fraction _ (W.nz z),e]
  ring

/-- A single fusion coefficient determines the sum of squared dimensions
of the ordinary central lifts. -/
theorem mass (sf : Squarefree (m^2*N+4)) : ∃ f : ℕ,
    N * (f : ℤ) = m^2 * ∑ i : L, weight ρ i := by
  obtain ⟨π,s⟩ := W.signed
  have e := W.moment
  have w := fun i => W.pair_term h i (π i) (s i) (fun a => by
    rw [← (W.pair_of_pos h i (π i) (s i) a).2]
    exact W.extreme h sf i a)
  simp_rw [w] at e
  rw [sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp π (fun i => (weight ρ i : ℂ)),← add_mul] at e
  let f := fusionMultiplicity ℂ z.rep z.rep (fusionDualClass ℂ z).rep
  refine ⟨f,?_⟩
  have t : (N : ℂ)*f = (m : ℂ)^2 * ∑ i : L, (weight ρ i : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs))
    linear_combination (N : ℂ)*e + (∑ i : L, (weight ρ i : ℂ))*W.factor h
  exact_mod_cast t

end Column
end Spectrum
end CatLib.IsNearIntegralAt
