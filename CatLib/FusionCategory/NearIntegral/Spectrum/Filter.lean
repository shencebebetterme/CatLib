/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:57:03 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Mass
public import CatLib.FusionCategory.NearIntegral.Spectrum.Projection
public import CatLib.FusionCategory.NearIntegral.Spectrum.PairBound

/-! # Eliminating intermediate eigenvalues with integral polynomials -/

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


local notation "M" => (m^2*N)
local notation "T" => boundedCandidates (M)
local notation "R" => (∏ k ∈ T, (M-k))

omit W [Fintype (SimpleClass (Center C))] in
theorem outer_value (t : ℤ) (S : Finset ℤ) (y : ℂ)
    (root : y^2-((t : ℂ)+2)*y+1 = 0) :
    traceFilter t S y = ((∏ k ∈ S, (t-k) : ℤ) : ℂ) := by
  rw [traceFilter,Int.cast_prod]
  refine prod_congr rfl fun k _ => ?_
  rw [Int.cast_sub]
  linear_combination ((k : ℂ)+2-y)*root

omit [Fintype (SimpleClass (Center C))] in
theorem roots : (D z)^2 - (((M : ℤ) : ℂ)+2)*D z + 1 = 0 ∧
    ((D z)⁻¹)^2 - (((M : ℤ) : ℂ)+2)*(D z)⁻¹ + 1 = 0 := by
  have e : D z + (D z)⁻¹ = ((M : ℤ) : ℂ)+2 := by
    rw [← W.inverse,W.dim,map_add,map_one,map_mul,map_intCast]
    rw [Int.cast_mul,Int.cast_pow]
    linear_combination (m : ℂ)*W.swap
  have nz := W.nz z
  rw [← e]
  constructor <;> field_simp <;> ring

include h

omit [Fintype (SimpleClass (Center C))] in
theorem ordinary_eval (i : L) (hi : B i = 0) : E i = D z * D i := by
  have f : D i = (A i : ℂ) := by rw [show D i = _ from decomp h p i,hi]; simp
  change D z * W.σ (D i) = _
  rw [f,map_intCast]

omit [Fintype (SimpleClass (Center C))] in
theorem reverse_eval (i j : L) (s : E i = D j ∨ E i = -D j) (hj : B j = 0) :
    E i = (D z)⁻¹ * D i := by
  have f : W.σ (D j) = D j := mul_left_cancel₀ (W.nz z) (W.ordinary_eval h j hj)
  have e : W.σ (E i) = E i := by
    rcases s with w|w <;> rw [w] <;> simp only [map_neg,f]
  rw [← e]
  change W.σ (D z * W.σ (D i)) = _
  rw [map_mul,W.inverse,W.twice h]

theorem filter_zero (i j : L) (s : E i = D j ∨ E i = -D j)
    (a : 0 < A i) (b : B i ≠ 0) (c : B j ≠ 0) (ne : B i ≠ B j) :
    traceFilter (M) (T) (E i / D i) = 0 := by
  have e := (W.pair_of_pos h i j s a).2
  have add : B i + B j = m * A i := by omega
  have di : D i = _ := decomp h p i
  have ei : E i = (A i : ℂ) + (B j : ℂ)*x := by rw [W.decomp_move h i,e]
  have x2 : x^2 = N * D z := by
    rw [W.dim,h.pivotal_quadratic,show (κ : ℂ) = m*(N : ℂ) by exact_mod_cast W.k]
    ring
  have eq : D i * E i = D z * (((A i)^2+N*(B i)*(B j) : ℤ) : ℂ) := by
    rw [di,ei]
    have ad : (B i : ℂ) + B j = m*(A i : ℂ) := by exact_mod_cast add
    rw [W.dim] at x2 ⊢
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow]
    linear_combination (A i : ℂ)*x*ad + (B i : ℂ)*(B j : ℂ)*x2
  obtain ⟨k,hk,ev⟩ := intermediate h.mass_positive
    (show 0 < B i from lt_of_le_of_ne (Int.natCast_nonneg _) b.symm)
    (show 0 < B j from lt_of_le_of_ne (Int.natCast_nonneg _) c.symm) ne add (W.nz z) x2
    di ei eq (W.integral i) (W.integral_inv h i)
  apply prod_eq_zero (W.bounded h i j s a b c ne hk ev)
  rw [ev,zero_mul]

theorem filtered_term (i j : L) (s : E i = D j ∨ E i = -D j) :
    (D i)^2 * (((E i / D i)^3 - E i / D i) * traceFilter (M) (T) (E i / D i)) =
      ((D z ^ 3 - D z) * (weight ρ i : ℂ) + ((D z)⁻¹ - D z) * (weight ρ j : ℂ)) * ((R : ℤ) : ℂ) := by
  have nz := W.nz i
  rw [← mul_assoc,show (D i)^2 * ((E i / D i)^3 - E i / D i) =
    E i ^ 3 / D i - E i * D i by field_simp]
  by_cases b : B i = 0
  · rw [W.pair_term h i j s (fun _ => Or.inl b),W.ordinary_eval h i b,
      mul_div_cancel_right₀ _ nz,outer_value _ _ _ W.roots.1]
  by_cases c : B j = 0
  · rw [W.pair_term h i j s (fun _ => Or.inr (Or.inl c)),W.reverse_eval h i j s c,
      mul_div_cancel_right₀ _ nz,outer_value _ _ _ W.roots.2]
  rw [weight_eq,weight_eq,ite_eq_right b,ite_eq_right c,Int.cast_zero,mul_zero,mul_zero,
    add_zero,zero_mul]
  by_cases w : 0 < A i ∧ B i ≠ B j
  · rw [W.filter_zero h i j s w.1 b c w.2,mul_zero]
  rw [W.pair_term h i j s (fun a => Or.inr (Or.inr (by by_contra ne; exact w ⟨a,ne⟩))),
    weight_eq,weight_eq,ite_eq_right b,ite_eq_right c,Int.cast_zero,mul_zero,mul_zero,
    add_zero,zero_mul]

/-- The product over the intermediate trace candidates clears all the
extra contributions to the cubic moment. No squarefree assumption. -/
theorem filtered_mass : N ∣ m^2 * R * ∑ i : L, weight ρ i := by
  obtain ⟨π,s⟩ := W.signed
  obtain ⟨f,e⟩ := filtered_moment (r) (centerRibbon_isModular p W.hs) z (M) (T)
  rw [← W.square] at e
  have w := fun i => W.filtered_term h i (π i) (s i)
  simp only [W.dim_eq,W.row] at e
  have ee : G^2 * (f : ℂ) = ∑ i : L, (D i)^2 *
      (((E i / D i)^3 - E i / D i) * traceFilter (M) (T) (E i / D i)) := e
  simp_rw [w] at ee
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp π (fun i => (weight ρ i : ℂ)),
    ← add_mul] at ee
  refine ⟨f,?_⟩
  have t : (m : ℂ)^2 * ((R : ℤ) : ℂ) * (∑ i : L, (weight ρ i : ℂ)) = N*(f : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs))
    linear_combination -(N : ℂ)*ee - (∑ i : L, (weight ρ i : ℂ))*((R : ℤ) : ℂ)*W.factor h
  exact_mod_cast t

end Column
end Spectrum
end CatLib.IsNearIntegralAt
