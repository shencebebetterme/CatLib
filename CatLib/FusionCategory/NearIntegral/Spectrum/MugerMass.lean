/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:06:57 +08:00
-/
module

public import CatLib.Modular.MugerMoments
public import CatLib.FusionCategory.NearIntegral.Spectrum.TwistDivisor
public import CatLib.FusionCategory.NearIntegral.Spectrum.PureBalance

/-! # Factoring dimensions and twist moments across the ordinary lifts -/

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

open scoped ComplexConjugate
local notation "T" => twistScalar ℂ (r)
local notation "J" => fun i : L => 2*B i-m*A i
local notation "R" => (x-W.σ x)
local notation "Q" => (N*(m^2*N+4) : ℤ)
variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "V" => U.tensorPreimage (Center.forget C)
local notation "H" => (V).centralizer
local notation "VL" => {i : L // (V).mem i}
local notation "HL" => {i : L // (H).mem i}
variable (nd : IsMugerNondegenerate (U.tensorPreimage (Center.forget C)).Category)
include mem

omit h in
theorem lift_dimension_sum : (∑ i : VL, ribbonSimpleDimension (r) i.val ^ 2) = ((P : ℤ) : ℂ) := by
  have h : IsNearIntegralAt ℂ ρ := ⟨U,mem⟩
  have e (i : L) : (if (V).mem i then D i ^ 2 else 0) = (weight ρ i : ℂ) := by
    rw [weight,preimage mem]
    split_ifs with b
    · rw [show D i = _ from decomp h p i]
      simp [b]
    simp
  rw [Int.cast_sum]
  simp_rw [W.dim_eq,← e]
  rw [← sum_filter]
  exact (sum_subtype (p:=(V).mem) (univ.filter (V).mem)
    (fun i => mem_filter.trans (and_iff_right (mem_univ i))) (fun i => D i ^ 2)).symm

omit W mem h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem product_dimension (i j k : L) (e : k.rep ≅ i.rep ⊗ j.rep) :
    D k = D i * D j := by
  have q := congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm
    (pivotalDimension_iso (centerPivotal p) e)
  change pivotalDimension ℂ (centerPivotal p) k.rep =
      pivotalDimension ℂ (centerPivotal p) (i.rep ⊗ j.rep) at q
  rw [pivotalDimension_tensor] at q
  simp only [pivotalDimension_centerPivotal] at q
  exact q

omit [Fintype (SimpleClass (Center C))] in
theorem product_coefficients (i j k : L) (hi : (V).mem i) (e : k.rep ≅ i.rep ⊗ j.rep) :
    D i = A i ∧ A k = A i * A j ∧ B k = A i * B j := by
  have di : D i = A i := by
    rw [show D i = _ from decomp h p i]
    simp [(preimage mem i).mp hi]
  refine ⟨di,W.independent ?_⟩
  rw [← show D k = _ from decomp h p k,product_dimension (p:=p) i j k e,di,show D j = _ from decomp h p j]
  push_cast
  ring

include nd
omit h in
theorem centralizer_dimension :
    G^2 = ((P : ℤ):ℂ) * ∑ i : HL, D i.val ^ 2 := by
  have w := (V).muger_square_sum nd (r) (fun i => D i ^ 2) (fun i j k _ _ e => by
    rw [W.dim_eq,product_dimension (p:=p) i j k e,mul_pow])
  rw [W.lift_dimension_sum mem] at w
  rw [W.square]
  simp_rw [W.dim_eq]
  exact w

theorem lift_mass_divides : P ∣ 2*N^2 := by
  have w := (V).muger_square_sum nd (r) (fun i => (A i : ℂ)^2) (fun i j k hi _ e => by
    obtain ⟨d,a,_⟩ := W.product_coefficients h mem i j k hi e
    rw [W.dim_eq,d,a,Int.cast_mul,mul_pow])
  rw [W.lift_dimension_sum mem] at w
  refine ⟨∑ i : HL, A i.val ^ 2,?_⟩
  rw [← W.ordinary_squares h]
  exact_mod_cast w

theorem centralizer_moment :
    ∃ g w : ℂ, IsIntegral ℤ w ∧ g * conj g = ((P : ℤ):ℂ) * w ∧
      (∑ i : L, T i ^ 2 * (J i : ℂ)^2) = g * ∑ i : HL, (J i.val : ℂ)^2 * T i.val ^ 2 := by
  obtain ⟨w,iw,eq⟩ := (V).secondGauss_subcategory nd (r)
  rw [W.lift_dimension_sum mem] at eq
  refine ⟨_,w,iw,eq,?_⟩
  rw [sum_congr rfl (show ∀ i ∈ (univ : Finset L), T i ^ 2 * (J i : ℂ)^2 =
    (J i : ℂ)^2 * T i ^ 2 from fun _ _ => mul_comm _ _)]
  apply (V).muger_weighted_sum nd (r) (fun i => (J i : ℂ)^2)
  intro i j k hi _ e
  obtain ⟨d,a,b⟩ := W.product_coefficients h mem i j k hi e
  have q : J k = A i * J j := by
    change 2*B k-m*A k = _
    rw [a,b]; ring
  rw [W.dim_eq,d,q,Int.cast_mul,mul_pow]

end Column
end Spectrum
end CatLib.IsNearIntegralAt
