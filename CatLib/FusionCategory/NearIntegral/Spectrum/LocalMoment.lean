/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:11:42 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Cubic
public import CatLib.FusionCategory.Center.CharacterSquare

/-! # A local moment of the Galois row on each simple of the base -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1100000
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

omit W in
private theorem local_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    (j l : SimpleClass T) (sd : fusionDualClass ℂ j = j) (f : ℕ)
    (a : fusionMultiplicity ℂ j.rep l.rep j.rep =
      (if l = fusionUnitClass ℂ then 1 else 0) + if l = j then f else 0) :
    ∑ i, (R.sMatrix ℂ j i ^ 2 / ribbonSimpleDimension R i -
      ribbonSimpleDimension R i - f * R.sMatrix ℂ j i) * R.sMatrix ℂ i l = 0 := by
  have unit : fusionDualClass ℂ (fusionUnitClass (C:=T) ℂ) = fusionUnitClass ℂ := by
    apply (simpleFusionMatrix_linearIndependent ℂ).injective
    rw [simpleFusionMatrix_dual,simpleFusionMatrix_unit,Matrix.transpose_one]
  have o := sMatrix_orthogonality R hm l (fusionUnitClass ℂ)
  have q := sMatrix_orthogonality R hm l j
  have v := categorical_verlinde R hm j l j
  simp only [unit,sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension] at o
  rw [sd] at q v
  rw [a] at v
  calc
    _ = (∑ i, R.sMatrix ℂ j i * R.sMatrix ℂ l i * R.sMatrix ℂ j i /
        ribbonSimpleDimension R i) - (∑ i, R.sMatrix ℂ l i * ribbonSimpleDimension R i) -
        f * ∑ i, R.sMatrix ℂ l i * R.sMatrix ℂ j i := by
      rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [sMatrix_swap R i l]
      ring
    _ = 0 := by rw [← v,o,q]; split_ifs <;> push_cast <;> ring

include h

theorem isolated (sat : (F : ℤ) = m^2) (l : L) (vl : vacuum l ≠ 0) :
    fusionMultiplicity ℂ z.rep l.rep z.rep =
      (if l = u then 1 else 0) + if l = z then F else 0 := by
  have zu : z ≠ u := fun e => W.nontrivial (by rw [e]; exact unit (p:=p))
  by_cases a : l = u
  · rw [a,ite_eq_left rfl,ite_eq_right zu.symm,add_zero]
    exact (Linear.homCongr ℂ (Iso.refl z.rep) (whiskerLeftIso z.rep (fusionUnitClassRepIso ℂ) ≪≫
      ρ_ z.rep)).finrank_eq.trans (by simp [simpleClass_hom_finrank])
  rw [ite_eq_right a,zero_add]
  by_cases b : l = z
  · rw [b,ite_eq_left rfl]
  rw [ite_eq_right b]
  have e := W.residual h
  rw [← (W.masses h).2] at sat
  have w : F = coeff z ρ ^ 2 := by dsimp only at sat; exact_mod_cast sat
  rw [← w,add_eq_right] at e
  have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e l
    (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,mem_univ _⟩⟩)
  exact (mul_eq_zero.mp t).resolve_left vl

theorem projected (sat : (F : ℤ) = m^2) (y : I) :
    ∑ i : L, (E i ^ 2 / D i - D i - F * E i) * coeff i y = 0 := by
  apply column_relation p W.hs (r) (centerBraidingTwist_induced p)
  intro l vl
  have q := local_aux (r) (centerRibbon_isModular p W.hs) z l W.self_dual F
    (W.isolated h sat l vl)
  simp only [W.dim_eq,W.row] at q
  change ∑ i : L, _ * ((r).sMatrix ℂ i l / G) = 0
  simp_rw [← mul_div_assoc]
  rw [← sum_div,q,zero_div]

theorem projected_reverse (sat : (F : ℤ) = m^2) (y : I) :
    ∑ i : L, (D i ^ 2 / E i - E i - F * D i) * coeff i y = 0 := by
  have e := congrArg W.σ (W.projected h sat y)
  rw [map_zero,map_sum] at e
  rw [← mul_zero (D z),← e,mul_sum]
  apply sum_congr rfl
  intro i _
  have nd := W.nz z
  have ne := (map_ne_zero W.σ).mpr (W.nz i)
  dsimp only
  simp only [map_mul,map_sub,map_div₀,map_pow,map_natCast,W.inverse,W.twice h]
  field_simp

private theorem local_term (i : L) :
    (N : ℂ) * (E i ^ 2 / D i - D i - F * E i + (D i ^ 2 / E i - E i - F * D i)) =
    G * (A i : ℂ) * ((K i : ℂ) - F) := by
  have nd := W.nz i
  have ne : E i ≠ 0 := mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr nd)
  rw [← W.dimension_sum h i]
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · have e : E i = -D i := by
      rw [W.decomp_move h i,show D i = _ from decomp h p i,← a]
      simp
    rw [e]
    field_simp
    ring
  rw [← (W.trace_eq h i a).1]
  have nz := W.nz z
  have ns := (map_ne_zero W.σ).mpr nd
  field_simp
  ring

/-- When the cubic coefficient attains its upper bound, every restriction
column separately has the same mean trace, with ordinary dimension weights. -/
theorem local_moment (sat : (F : ℤ) = m^2) (y : I) :
    ∑ i : L, A i * (K i - m^2) * (coeff i y : ℤ) = 0 := by
  rw [← sat]
  apply Int.cast_injective (α:=ℂ)
  push_cast
  apply mul_left_cancel₀ (sphericalGlobalDimension_ne_zero p W.hs)
  rw [mul_zero,mul_sum]
  simp_rw [← mul_assoc,← W.local_term h, mul_assoc (N : ℂ),add_mul]
  rw [← mul_sum,sum_add_distrib,W.projected h sat,W.projected_reverse h sat,add_zero,mul_zero]

omit h in
theorem induced (y : I) :
    ∑ i : L, D i * (coeff i y : ℂ) = G * pivotalDimension ℂ p y.rep := by
  have e := character_induced (pivotalCharacter p) y
  rw [character_average] at e
  simp only [pivotalCharacter_of,sphericalDimension_real p W.hs,← sq] at e
  rw [← e]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem moved_induced (y : I) (hy : y ≠ ρ) :
    ∑ i : L, E i * (coeff i y : ℂ) = G * (n y : ℂ) := by
  have t : pivotalDimension ℂ p y.rep = (n y : ℂ) := by
    simp [h.pivotal_dimension p hy,h.fusion_natural hy]
  have d := W.induced y
  rw [t] at d
  have w := congrArg W.σ d
  simp only [map_sum,map_mul,map_natCast,map_intCast] at w
  simp_rw [mul_assoc (D z), ← mul_sum,w]
  rw [← map_sum]
  change D z * (W.σ G * (n y : ℂ)) = _
  rw [W.quotient,← mul_assoc,div_mul_cancel₀ _ ((map_ne_zero W.σ).mpr
    (sphericalGlobalDimension_ne_zero p W.hs))]

theorem total (y : I) (hy : y ≠ ρ) :
    ∑ i : L, A i * (coeff i y : ℤ) = 2*N*n y := by
  have t : pivotalDimension ℂ p y.rep = (n y : ℂ) := by
    simp [h.pivotal_dimension p hy,h.fusion_natural hy]
  have d := W.induced y
  rw [t] at d
  have e := W.moved_induced h y hy
  apply Int.cast_injective (α:=ℂ)
  push_cast
  apply mul_left_cancel₀ (sphericalGlobalDimension_ne_zero p W.hs)
  rw [mul_sum]
  simp_rw [← mul_assoc,← W.dimension_sum h,mul_assoc (N : ℂ),add_mul]
  rw [← mul_sum,sum_add_distrib,d,e]
  dsimp only
  push_cast
  ring

/-- At κ = N the trace-weighted ordinary parts assemble to twice the
ordinary regular object scaled by N, coefficient by coefficient. -/
theorem regular (sat : (F : ℤ) = m^2) (y : I) (hy : y ≠ ρ) :
    ∑ i : L, A i * K i * (coeff i y : ℤ) = 2*m^2*N*n y := by
  have e := W.local_moment h sat y
  simp_rw [mul_sub,sub_mul,mul_right_comm _ (m^2) (coeff _ y : ℤ)] at e
  rw [sum_sub_distrib,← sum_mul, W.total h y hy] at e
  linear_combination e

end Column
end Spectrum
end CatLib.IsNearIntegralAt
