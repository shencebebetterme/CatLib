/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:45:07 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.IntegralRow

/-! # The corrected rows preserve twists -/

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
local notation "θ" => twistScalar ℂ (r)

omit h in
theorem row_twist (i : L) :
    ∑ k : L, (Z i k : ℂ) * (θ k * D k) = θ i * E i := by
  have tz : θ z = 1 := by
    simpa only [W.vacuum_one,Nat.cast_one,mul_one] using
      twist_fixed p (r) (centerBraidingTwist_induced p) z
  have e := sMatrix_balancing_sum (r) z i
  rw [tz,one_mul,W.row] at e
  simpa only [ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq,Int.cast_natCast,mul_assoc] using e.symm

theorem reduced_twist (i : L) :
    ∑ k : L, (R i k : ℂ) * (θ k * D k) = m * (θ i * E i) := by
  have tw (j : L) (a : vacuum j = 1) : θ j = 1 := by
    simpa only [a,Nat.cast_one,mul_one] using
      twist_fixed p (r) (centerBraidingTwist_induced p) j
  have ez : E z = 1 := by
    rw [W.decomp_move h,(W.masses h).1,(W.masses h).2,mul_one,sub_self]
    simp
  have w : ∑ k : L, (g k : ℂ) * (θ k * D k) = 0 := by
    have e := W.row_twist z
    rw [tw z W.vacuum_one,ez,one_mul] at e
    simp only [Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_mul,sum_sub_distrib,
      ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,tw _ vacuum_unit,unit (p:=p)]
    exact sub_eq_zero.mpr e
  have t (j : L) : (R i j : ℂ) * (θ j * D j) =
      m*((Z i j : ℂ)*(θ j * D j)) - (B i : ℂ)*((g j : ℂ)*(θ j * D j)) := by
    push_cast
    ring
  simp_rw [t,sum_sub_distrib,← mul_sum]
  rw [w,mul_zero,sub_zero]
  exact congrArg (fun z : ℂ => (m : ℂ) * z) (W.row_twist i)

theorem row_partner (i j : L) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (eq : ∀ k, R i k = if j = k then m*s else 0) :
    θ j = θ i ∧ A j = A i ∧ s * B j = m * A i - B i ∧
    s = (if A i = 0 then -1 else 1) := by
  have d := W.reduced_dimension h i
  have t := W.reduced_twist h i
  simp only [eq,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    Int.cast_mul,mul_assoc] at d t
  have mp : (m:ℂ) ≠ 0 := by exact_mod_cast W.mp.ne'
  have e : (s : ℂ)*D j = E i := mul_left_cancel₀ mp d
  have w : θ j = θ i := by
    have eq0 : (s : ℂ)*(θ j * D j) = θ i * E i := mul_left_cancel₀ mp t
    rw [mul_left_comm,e] at eq0
    exact mul_right_cancel₀ (mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr (W.nz i))) eq0
  rw [W.decomp_move h i,show D j = _ from decomp h p j] at e
  obtain ⟨aa,bb⟩ := W.independent (a:=s*A j) (b:=s*B j) (c:=A i) (d:=m*A i-B i) (by
    push_cast at e ⊢
    linear_combination e)
  refine ⟨w,?_,bb,?_⟩
  · have ai := ordinary_nonneg (ρ:=ρ) i
    have aj := ordinary_nonneg (ρ:=ρ) j
    rcases hs with rfl|rfl
    · exact (one_mul _).symm.trans aa
    rw [neg_one_mul] at aa
    omega
  rcases hs with rfl|rfl
  · rw [ite_eq_right]
    intro a
    rw [a,mul_zero,zero_sub,one_mul] at bb
    have bi : B i = 0 := by dsimp only at bb ⊢; omega
    apply W.nz i
    rw [show D i = _ from decomp h p i,a,bi]
    simp
  · rw [ite_eq_left]
    have ai := ordinary_nonneg (ρ:=ρ) i
    have aj := ordinary_nonneg (ρ:=ρ) j
    rw [neg_one_mul] at aa
    omega

end Column
end Spectrum
end CatLib.IsNearIntegralAt
