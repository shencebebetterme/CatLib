/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:13:29 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.ExceptionalLifts

/-! # Pure exceptional constituents of products and vacuum multiplicities -/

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

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
variable [Fintype (SimpleClass (Center C))]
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

local notation "J" => fun i : L => m*A i-B i
include h


local notation "f" => fun i b j : L =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep b) (SimpleClass.rep j) : ℤ)

/-- Multiplying a pure object by any central simple gives a signed sum
determined by the ordinary part of the second factor. -/
theorem pure_product (i b : L) (a : A i = 0) :
    ∑ j : L, f i b j * J j = -(B i * A b) := by
  have t : ∑ j : L, (f i b j : ℂ) * D j = D i * D b := by
    have w := pivotalDimension_tensor ℂ (centerPivotal p) i.rep b.rep
    rw [pivotalDimension_sum_simples] at w
    simp_rw [pivotalDimension_centerPivotal] at w
    simpa only [fusionMultiplicity,Int.cast_natCast] using w
  have e : D i = B i * x := by rw [show D i = _ from decomp h p i,a]; simp
  rw [e,show D b = _ from decomp h p b] at t
  simp_rw [show ∀ j : L, D j = _ from decomp h p] at t
  have w : (∑ j : L, (f i b j : ℂ) * (A j : ℂ)) +
      (∑ j : L, (f i b j : ℂ) * (B j : ℂ))*x =
      (B i : ℂ)*B b*N + ((B i : ℂ)*(A b + (m : ℂ)*N*B b))*x := by
    rw [sum_mul,← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (t.trans ?_)
    · ring
    · have v := h.pivotal_quadratic p
      rw [show (κ : ℂ) = (m : ℂ)*N by exact_mod_cast W.k] at v
      linear_combination (B i : ℂ)*B b*v
  have q := W.independent
    (a:=∑ j : L, f i b j * A j) (b:=∑ j : L, f i b j * B j)
    (c:=B i*B b*N) (d:=B i*(A b + m*N*B b)) (by
      simpa only [Int.cast_sum,Int.cast_add,Int.cast_mul] using w)
  have eq (j : L) : f i b j * J j = m*(f i b j * A j) - f i b j * B j := by
    dsimp only
    ring
  simp_rw [eq,sum_sub_distrib,← mul_sum,q.1,q.2]
  ring

/-- Every vacuum constituent acts nontrivially between pure simples. -/
theorem reaches_pure (i b : L) (a : A i = 0) (v : 0 < vacuum b) :
    ∃ j : L, A j = 0 ∧ 0 < fusionMultiplicity ℂ i.rep b.rep j.rep := by
  have ne : fusionUnitClass (C:=C) ℂ ≠ ρ := by
    obtain ⟨S,s⟩ := h
    exact (s _).mp S.unit
  have pos := positive_mass h (i:=b) ne v.ne'
  have bi : 0 < B i := by
    refine lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm ?_)
    intro z0
    apply W.nz i
    rw [show D i = _ from decomp h p i,a,z0]
    simp
  by_contra! no
  obtain ⟨π,s⟩ := W.signed
  have t := W.pure_product h i b a
  apply (neg_neg_of_pos (mul_pos bi pos)).not_ge
  rw [← t]
  apply sum_nonneg
  intro j _
  rcases (ordinary_nonneg (ρ:=ρ) j).eq_or_lt with q|q
  · rw [show f i b j = 0 by dsimp only; exact_mod_cast Nat.eq_zero_of_le_zero (no j q.symm)]
    simp
  rw [show J j = _ from (W.pair_of_pos h j _ (s j) q).2]
  exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

omit W in
theorem pure_gram (i b j : L) (a : A i = 0) :
    vacuum b * fusionMultiplicity ℂ i.rep b.rep j.rep ≤ coeff i ρ * coeff j ρ := by
  have q := gram_eq_fusion i j
  rw [sum_eq_single_of_mem ρ (mem_univ _)] at q
  · rw [q]
    exact single_le_sum («f»:=fun k : L => vacuum k * fusionMultiplicity ℂ i.rep k.rep j.rep) (fun _ _ => Nat.zero_le _) (mem_univ b)
  · intro y _ hy
    have z0 : coeff i y = 0 := of_not_not fun e => (positive_mass h hy e).ne' a
    rw [z0,zero_mul]

theorem vacuum_bound (i b : L) (a : A i = 0) (v : 0 < vacuum b) :
    ∃ j : L, A j = 0 ∧ vacuum b ≤ coeff i ρ * coeff j ρ := by
  obtain ⟨j,q,t⟩ := W.reaches_pure h i b a v
  exact ⟨j,q,(Nat.le_mul_of_pos_right _ t).trans (pure_gram h i b j a)⟩


theorem commutative_of_pure_one (one : ∀ i : L, A i = 0 → coeff i ρ = 1) :
    IsMulCommutative (GrothendieckRing C) := by
  obtain ⟨i,a⟩ : ∃ i : L, A i = 0 := by
    by_contra! no
    have q := W.pure_lower h
    simp only [ite_eq_right (no _),sum_const_zero] at q
    exact (mul_pos (by decide : 0 < (2:ℤ)) h.mass_positive).not_ge q
  refine (commutative_iff_multiplicity_free p).mpr fun b => ?_
  rw [vacuum_induction]
  by_cases v : 0 < vacuum b
  · obtain ⟨j,pj,t⟩ := W.vacuum_bound h i b a v
    rw [one i a,one j pj,one_mul] at t
    exact t
  omega

theorem many_lifts (sf : Squarefree (N*(m^2*N+4))) :
    2*N ≤ ((univ.filter fun i : L => Nonempty (ρ.rep ≅ i.rep.1)).card : ℤ) := by
  refine (W.pure_lower h).trans ?_
  rw [← sum_boole]
  apply sum_le_sum
  intro i _
  split_ifs with a b
  · dsimp only
    rw [W.pure_one h sf i a]
    simp
  · exact (b (W.pure_lift h sf i a)).elim
  · exact zero_le_one
  · exact le_rfl

end Column
end Spectrum

open Spectrum
include h

/-- Proposition 4.4 with squarefree discriminant of the exceptional
quadratic. No relative primality assumption on κ/N is needed. -/
theorem commutative_of_squarefree_discriminant
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (sf : Squarefree ((κ : ℤ)^2+4*N)) :
    IsMulCommutative (GrothendieckRing C) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨m,km⟩ := h.mass_dvd_kappa irr
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr (m:=m) (km.trans (mul_comm _ _))
  rw [km,show (N*m)^2+4*N=N*(m^2*N+4) by ring] at sf
  exact W.commutative_of_pure_one h (W.pure_one h sf)

/-- At least twice the ordinary dimension many pairwise inequivalent
half-braidings on the exceptional simple. -/
theorem exceptional_lifts_of_squarefree_discriminant [Fintype (SimpleClass (Center C))]
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (sf : Squarefree ((κ : ℤ)^2+4*N)) :
    2*N ≤ ((univ.filter fun i : L => Nonempty (ρ.rep ≅ i.rep.1)).card : ℤ) := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨m,km⟩ := h.mass_dvd_kappa irr
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr (m:=m) (km.trans (mul_comm _ _))
  rw [km,show (N*m)^2+4*N=N*(m^2*N+4) by ring] at sf
  exact W.many_lifts h sf

end CatLib.IsNearIntegralAt
