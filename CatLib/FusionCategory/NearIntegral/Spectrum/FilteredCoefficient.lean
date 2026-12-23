/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:19:13 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SquareCoefficient

/-! # An unconditional divisibility for each simple of the centralizer -/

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
local notation "S" => (r).sMatrix ℂ
local notation "P" => (∑ i : L, weight ρ i)
include W

local notation "Q" => fun j i : L => if B i = 0 then D i * S j i else 0
include h


local notation "M" => m^2*N
local notation "J" => boundedCandidates (M)
local notation "R" => (∏ k ∈ J, (M-k))

private theorem filter_pair (i l j : L) (s : E i = D l ∨ E i = -D l)
    (e : (D z)^2 * W.σ (D i * S j i) = D l * S j l) :
    (E i * E i * S j i / D i - D i * S j i) * traceFilter (M) (J) (E i / D i) =
      ((D z)^2 - 1) * (Q j i - W.σ.symm (Q j l)) * ((R : ℤ) : ℂ) := by
  by_cases b : B i = 0
  · rw [W.paired_link h i l j s e (fun _ => Or.inl b), W.ordinary_eval h i b,
      mul_div_cancel_right₀ _ (W.nz i),outer_value _ _ _ W.roots.1]
  by_cases c : B l = 0
  · rw [W.paired_link h i l j s e (fun a => Or.inr (Or.inl
      ((W.pair_of_pos h i l s a).2.trans c))),W.reverse_eval h i l s c,
      mul_div_cancel_right₀ _ (W.nz i),outer_value _ _ _ W.roots.2]
  have zero : Q j i - W.σ.symm (Q j l) = 0 := by
    simp only [ite_eq_right b,ite_eq_right c,map_zero,sub_zero]
  by_cases w : 0 < A i ∧ B i ≠ B l
  · rw [W.filter_zero h i l s w.1 b c w.2,zero,mul_zero,mul_zero,zero_mul]
  have t (a : 0 < A i) : B i = m*A i-B i := by
    rw [(W.pair_of_pos h i l s a).2]
    exact by_contra fun ne => w ⟨a,ne⟩
  rw [W.paired_link h i l j s e (fun a => Or.inr (Or.inr (t a))),zero,mul_zero,zero_mul,zero_mul]

variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => U.tensorPreimage (Center.forget C)
include mem

/-- Each coefficient of the filtered square gives its own divisibility.
At the Galois partner this specializes to the cubic moment test. -/
theorem filtered_coefficient (j : L) (hj : (T).centralizer.mem j) :
    N ∣ m * R * B j * P := by
  obtain ⟨π,s⟩ := W.signed_link
  obtain ⟨f,e⟩ := filtered_link (r) (centerRibbon_isModular p W.hs) z j (M) (J)
  rw [← W.square] at e
  have w (i : L) := W.filter_pair h i (π i) j (s i).1 ((s i).2 j)
  simp only [W.dim_eq,W.row] at e
  simp_rw [w] at e
  rw [← sum_mul,← mul_sum,sum_sub_distrib,← map_sum,Equiv.sum_comp π (Q j),
    W.ordinary_link mem,ite_eq_left hj,map_mul,map_sum] at e
  have inv : W.σ.symm (D j) = W.σ (D j) := by
    apply W.σ.injective
    rw [AlgEquiv.apply_symm_apply,W.twice h]
  simp only [map_intCast,inv] at e
  refine ⟨f,?_⟩
  apply (Int.cast_injective (α := ℂ))
  have t := W.coefficient_factor h j
  simp only [Int.cast_mul]
  rw [Int.cast_sum]
  apply mul_left_cancel₀ (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs))
  linear_combination -(N : ℂ)*e - ((R : ℤ) : ℂ)*(∑ i : L, (weight ρ i : ℂ))*t

theorem repeated_filtered (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (j : L) (hj : (T).centralizer.mem j) (b : L) (v : 1 < vacuum b) :
    vacuum b ^ 2 ≤ Int.gcd N (m * R * B j) :=
  h.vacuum_sq_le_gcd irr _ (W.filtered_coefficient h mem j hj) b v

theorem commutative_of_filtered (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (j : L) (hj : (T).centralizer.mem j) (small : Int.gcd N (m * R * B j) < 4) :
    IsMulCommutative (GrothendieckRing C) :=
  h.commutative_of_small_gcd irr _ (W.filtered_coefficient h mem j hj) small

end Column
end Spectrum
end CatLib.IsNearIntegralAt
