/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:43:45 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Orthogonal

/-! # When the normalized row is an integral vector -/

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

local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep
local notation "M" => m^2*N
include h

local notation "Z" => fun i j : L =>
  (fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j) : ℤ)
local notation "Y" => fun i j l : L =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep j) (SimpleClass.rep l) : ℤ)
local notation "dual" => fusionDualClass (C:=Center C) ℂ

local notation "g" => fun j : L => (Z z j - if u = j then (1:ℤ) else 0)
local notation "R" => fun i j : L => m * Z i j - B i * g j

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem single_of_dvd {J : Type*} [Fintype J] (w : J → ℤ)
    (m : ℤ) (mp : 0 < m) (q : ∑ k, w k * w k = m^2)
    (dv : ∀ k, m ∣ w k) :
    ∃ j : J, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ k, w k = if j = k then m*s else 0 := by
  have ne : ∃ j, w j ≠ 0 := by
    by_contra! e
    simp only [e,mul_zero,sum_const_zero] at q
    exact (sq_pos_of_pos mp).ne q
  obtain ⟨j,hj⟩ := ne
  have nz := sq_pos_of_ne_zero hj
  have le := Int.le_of_dvd nz (pow_dvd_pow_of_dvd (dv j) 2)
  rw [← sum_erase_add _ _ (mem_univ j),← sq] at q
  have tiny : ∑ k ∈ univ.erase j, w k * w k ≤ 0 := by omega
  obtain ⟨s,e⟩ := dv j
  refine ⟨j,s,?_,fun k => ?_⟩
  · have q0 := sum_nonneg (s:=univ.erase j) fun k _ => mul_self_nonneg (w k)
    have eq : w j ^ 2 = m^2 := by omega
    rw [e,mul_pow] at eq
    have se := mul_left_cancel₀ (sq_pos_of_pos mp).ne' (eq.trans (mul_one _).symm)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (se.trans (one_pow 2).symm)
  split_ifs with a
  · exact a ▸ e
  have w0 := (single_le_sum (f:=fun k => w k*w k) (fun k _ => mul_self_nonneg _)
    (mem_erase.mpr ⟨Ne.symm a,mem_univ k⟩)).trans tiny
  nlinarith

variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => (U.tensorPreimage (Center.forget C)).centralizer
include mem

theorem integral_row (mass : N * (F : ℤ) = m^2*P)
    (i : L) (hi : (T).mem i) (dv : ∀ k, m ∣ B i * g k) :
    ∃ j : L, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ k, R i k = if j = k then m*s else 0 := by
  have q := W.orthogonal h mem mass i i hi hi
  rw [ite_eq_left rfl,mul_one] at q
  exact single_of_dvd (R i) m W.mp q fun k =>
    dvd_sub (dvd_mul_right _ _) (dv k)

omit mem in
theorem reduced_dimension (i : L) :
    ∑ k : L, (R i k : ℂ) * D k = m * E i := by
  have w : ∑ k : L, (g k : ℂ) * D k = D z * D z - 1 := by
    simp only [Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_mul,sum_sub_distrib,
      ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,unit (p:=p)]
    rw [product_dim]
  have t (j : L) : (R i j : ℂ) * D j =
      m*((Z i j : ℂ)*D j) - (B i : ℂ)*((g j : ℂ)*D j) := by
    push_cast
    ring
  rw [W.decomp_move h i]
  simp_rw [t,sum_sub_distrib,← mul_sum]
  rw [w,product_dim,show D i = _ from decomp h p i,show D z = _ from W.dim]
  push_cast
  ring

end Column
end Spectrum
end CatLib.IsNearIntegralAt
