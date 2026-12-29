/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:30:58 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Exact

/-! # Sharp bounds for the cubic fusion coefficient of the Galois vacuum -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 330000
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
private theorem self_dual_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    (j : SimpleClass T) (pos : ∑ i, R.sMatrix ℂ j i ^ 2 ≠ 0) : fusionDualClass ℂ j = j := by
  by_contra nz
  apply pos
  have q := sMatrix_orthogonality R hm j (fusionDualClass ℂ j)
  simpa only [fusionDualClass_involutive ℂ _,ite_eq_right (Ne.symm nz),sq] using q

theorem self_dual : fusionDualClass ℂ z = z := by
  apply self_dual_aux (r) (centerRibbon_isModular p W.hs)
  obtain ⟨π,s⟩ := W.signed
  have e (i : L) : (r).sMatrix ℂ z i ^ 2 = ribbonSimpleDimension (r) (π i) ^ 2 := by
    rw [W.row,W.dim_eq]
    rcases s i with t|t <;> simp only [t,neg_sq]
  simp_rw [e]
  rw [Equiv.sum_comp π (fun i => ribbonSimpleDimension (r) i ^ 2),← W.square]
  exact pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs)

theorem vacuum_one : vacuum z = 1 := by
  have fix := s_fixed p W.hs (r) (centerBraidingTwist_induced p)
  have eq (i : L) : centerNormalizedS p (r) z i = W.σ (centerNormalizedS p (r) (u) i) := by
    change (r).sMatrix ℂ z i / G = W.σ ((r).sMatrix ℂ (u) i / G)
    rw [W.row,W.quotient,sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq,map_div₀]
    have nz := sphericalGlobalDimension_ne_zero p W.hs
    have ne := (map_ne_zero W.σ).mpr nz
    field_simp
  have e := congrArg W.σ (fix (u))
  simp only [map_sum,map_mul,map_natCast,vacuum_unit,Nat.cast_one,← eq] at e
  rw [fix,map_one] at e
  exact_mod_cast e

include h

omit [Fintype (SimpleClass (Center C))] in
theorem masses : A z = 1 ∧ B z = m := by
  apply W.independent
  rw [Int.cast_one,← W.dim]
  exact decomp h p z |>.symm

theorem trace_nonneg (i : L) : 0 ≤ K i := by
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · simp [traceValue,← a]
  have cp : 0 ≤ m*A i-B i := by
    obtain ⟨π,t⟩ := W.signed
    rw [(W.pair_of_pos h i _ (t i) a).2]
    exact Int.natCast_nonneg _
  have np := h.mass_positive
  dsimp only [traceValue]
  rw [ite_eq_right a.ne']
  exact Int.ediv_nonneg (by positivity) (by positivity)

omit [Fintype (SimpleClass (Center C))] in
theorem contribution : (A z)^2 * K z = m^2 * N := by
  change (A z)^2 * traceValue N m (A z) (B z) = _
  rw [(W.masses h).1,(W.masses h).2]
  simp only [traceValue,mul_one,one_ne_zero,ite_false,sub_self,mul_zero,add_zero,one_pow,Int.ediv_one,one_mul]
  rw [show m-2*m = -m by ring,neg_sq]
  exact mul_comm _ _

theorem positive : 0 < F := by
  have e := W.exact_moment h
  rw [W.self_dual] at e
  have pos : 0 < ∑ i : L, (A i)^2 * K i := by
    refine sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (W.trace_nonneg h i)) ⟨z,mem_univ _,?_⟩
    rw [W.contribution h]
    exact mul_pos (sq_pos_of_pos W.mp) h.mass_positive
  rw [← e] at pos
  exact_mod_cast pos_of_mul_pos_right pos (by positivity)

/-- The exceptional column restricts over the ordinary labels to the unit alone. -/
theorem coeff_nonunit (i : I) (ne : i ≠ ρ) (nu : i ≠ fusionUnitClass ℂ) :
    coeff z i = 0 := by
  have e := (W.masses h).1
  change (∑ i ∈ univ.erase ρ, (coeff z i : ℤ) * n i) = 1 at e
  have q : (∑ i ∈ univ.erase ρ, coeff z i * fusionMultiplicity ℂ i.rep ρ.rep ρ.rep) = 1 := by
    dsimp only at e
    exact_mod_cast e
  let v := fusionUnitClass (C:=C) ℂ
  have hv : v ≠ ρ := by
    obtain ⟨S,s⟩ := h
    exact (s v).mp S.unit
  have mem := mem_erase.mpr ⟨hv,mem_univ _⟩
  have pos (i : I) (ne : i ≠ ρ) : 0 < fusionMultiplicity ℂ i.rep ρ.rep ρ.rep := by
    have w := fusionFPDim_rep_pos ℂ i
    rw [h.fusion_natural ne] at w
    exact_mod_cast w
  have cv : coeff z v = 1 := W.vacuum_one
  rw [← sum_erase_add _ _ mem,cv,one_mul] at q
  have pv := pos v hv
  have hi : i ∈ (univ.erase ρ).erase v := mem_erase.mpr ⟨nu,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  have nz := (pos i (mem_erase.mp (mem_erase.mp hi).2).1).ne'
  have w := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (coeff z j *
    fusionMultiplicity ℂ j.rep ρ.rep ρ.rep)) (s:= (univ.erase ρ).erase v)).mp (by omega) i hi
  exact (mul_eq_zero.mp w).resolve_right nz

/-- The Gram identity includes contributions 1 and f from the two vacuum
labels. All remaining terms are nonnegative. -/
theorem gram_identity :
    (∑ i : L, vacuum i * fusionMultiplicity ℂ z.rep i.rep z.rep : ℕ) = 1 + coeff z ρ ^ 2 := by
  rw [← gram_eq_fusion, ← sum_erase_add _ _ (mem_univ ρ),sq]
  congr 1
  let v := fusionUnitClass (C:=C) ℂ
  have hv : v ≠ ρ := by
    obtain ⟨S,s⟩ := h
    exact (s v).mp S.unit
  have mem := mem_erase.mpr ⟨hv,mem_univ _⟩
  have cv : coeff z v = 1 := W.vacuum_one
  rw [← sum_erase_add _ _ mem,cv,sum_eq_zero,zero_add,one_mul]
  intro i hi
  rw [W.coeff_nonunit h i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1,zero_mul]

theorem residual :
    (∑ i ∈ (univ.erase (u)).erase z, vacuum i * fusionMultiplicity ℂ z.rep i.rep z.rep : ℕ) + F =
      coeff z ρ ^ 2 := by
  have eq := W.gram_identity h
  have zu : z ≠ u := fun e => W.nontrivial (by rw [e]; exact unit (p:=p))
  have f : fusionMultiplicity ℂ z.rep (u).rep z.rep = 1 :=
    (Linear.homCongr ℂ (Iso.refl z.rep) (whiskerLeftIso z.rep (fusionUnitClassRepIso ℂ) ≪≫
      ρ_ z.rep)).finrank_eq.trans (by simp [simpleClass_hom_finrank])
  rw [← sum_erase_add _ _ (mem_univ (u)),← sum_erase_add _ _ (mem_erase.mpr ⟨zu,mem_univ _⟩),
    f,vacuum_unit,W.vacuum_one,one_mul,one_mul,add_comm 1] at eq
  exact Nat.add_right_cancel eq

theorem upper : (F : ℤ) ≤ m^2 := by
  rw [← (W.masses h).2]
  dsimp only
  exact_mod_cast (show F ≤ coeff z ρ ^ 2 by rw [← W.residual h]; exact Nat.le_add_left _ _)

/-- When κ = N, the square of the Galois vacuum intersects the induced
unit only at the unit and its Galois partner, both with multiplicity one. -/
theorem minimal (one : m = 1) :
    F = 1 ∧ ∀ i : L, vacuum i ≠ 0 → i ≠ u → i ≠ z →
      fusionMultiplicity ℂ z.rep i.rep z.rep = 0 := by
  have b := W.upper h
  rw [one,one_pow] at b
  have cn : coeff z ρ = 1 := by
    have e := (W.masses h).2.trans one
    dsimp only at e
    exact_mod_cast e
  have pp := W.positive h
  have f : F = 1 := by omega
  refine ⟨f,fun i v a w => ?_⟩
  have e := W.residual h
  rw [f,cn,one_pow,add_eq_right] at e
  have t := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp e i
    (mem_erase.mpr ⟨w,mem_erase.mpr ⟨a,mem_univ _⟩⟩)
  exact (mul_eq_zero.mp t).resolve_left v

end Column
end Spectrum
end CatLib.IsNearIntegralAt
