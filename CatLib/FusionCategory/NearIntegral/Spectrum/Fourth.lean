/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:24:14 +08:00
-/
module

public import CatLib.Modular.ProductNorm
public import CatLib.FusionCategory.NearIntegral.Spectrum.Cubic

/-! # The fourth moment of the Galois vacuum -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1200000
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


local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep

local notation "H" => Module.finrank ℂ (z.rep ⊗ z.rep ⟶ z.rep ⊗ z.rep)


omit W in
private theorem square_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    (i : SimpleClass T) (sd : fusionDualClass ℂ i = i) :
    (∑ j, ribbonSimpleDimension R j ^ 2) *
      ((Module.finrank ℂ (i.rep ⊗ i.rep ⟶ i.rep ⊗ i.rep) : ℂ) - 1) =
      ∑ j, (R.sMatrix ℂ i j ^ 4 / ribbonSimpleDimension R j ^ 2 - R.sMatrix ℂ i j ^ 2) := by
  have o := sMatrix_orthogonality R hm i i
  rw [sd,ite_eq_left rfl] at o
  simp only [← sq] at o
  rw [sum_sub_distrib,o,mul_sub,mul_one,product_norm ℂ R hm,sd]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sMatrix_swap R j i,show (4:ℕ) = 2+2 by decide,pow_add,sq (R.sMatrix ℂ i j)]

theorem square_moment :
    G^2 * ((H : ℂ)-1) = ∑ i : L, (E i^4 / D i^2 - E i^2) := by
  have eq := square_aux (r) (centerRibbon_isModular p W.hs) z W.self_dual
  rw [← W.square] at eq
  simpa only [W.row,W.dim_eq] using eq

omit W [Fintype (SimpleClass (Center C))] in
private theorem pair_fourth {d e : ℂ} (nd : d ≠ 0) (ne : e ≠ 0) :
    e^4/d^2 - e^2 + (d^4/e^2 - d^2) =
      (e^3/d-e*d + (d^3/e-d*e)) * (e/d+d/e) := by
  field_simp
  ring

include h

theorem square_reverse :
    G^2 * ((H : ℂ)-1) = ∑ i : L, (D i^4 / E i^2 - D i^2) := by
  have e := congrArg W.σ W.square_moment
  rw [map_mul,map_pow,map_sub,map_natCast,map_one] at e
  conv_rhs at e => rw [map_sum]
  have gg : G = D z * W.σ G := by
    rw [W.quotient,div_mul_cancel₀ _ ((map_ne_zero W.σ).mpr (sphericalGlobalDimension_ne_zero p W.hs))]
  rw [gg,mul_pow,mul_assoc,e,mul_sum]
  apply sum_congr rfl
  intro i _
  have nz := W.nz z
  have ne := (map_ne_zero W.σ).mpr (W.nz i)
  dsimp only
  simp only [map_sub,map_div₀,map_pow,map_mul,W.inverse,W.twice h]
  field_simp

theorem square_term (i : L) :
    (N : ℂ)^2*(E i^4 / D i^2 - E i^2 + (D i^4 / E i^2 - D i^2)) =
      G^2*((A i : ℂ)^2*(K i : ℂ)*((K i : ℂ)+2)) := by
  have nd := W.nz i
  have ne : E i ≠ 0 := mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr nd)
  rw [pair_fourth nd ne,← mul_assoc,W.cubic_term h]
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · simp only [← a, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero]
  · rw [← (W.trace_eq h i a).1, sub_add_cancel,mul_assoc (G^2)]

/-- The fourth moment counts the dimension of the endomorphisms of z ⊗ z. -/
theorem fourth_moment :
    2*N^2*((H : ℤ)-1) = ∑ i : L, (A i)^2 * K i * (K i+2) := by
  have t := sum_congr (rfl : (univ : Finset L) = univ) fun i _ => W.square_term h i
  rw [← mul_sum,sum_add_distrib,← W.square_moment,← W.square_reverse h,← mul_sum] at t
  have eu : 2*(N : ℂ)^2*((H : ℂ)-1) =
      ∑ i : L, (A i : ℂ)^2*(K i : ℂ)*((K i : ℂ)+2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs))
    linear_combination t
  exact_mod_cast eu

end Column
end Spectrum
end CatLib.IsNearIntegralAt
