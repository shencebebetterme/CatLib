/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:38:45 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.RowObstruction

/-! # Squarefree common divisors in the commutativity test -/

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

local notation "g" => fun j : L => Z z j
local notation "ps" => (∑ j : L, if A j = 0 then g j ^ 2 else 0)

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem shared_aux {m nn b f l : ℤ}
    (sf : Squarefree (m^2*nn+4)) (co : Squarefree (Int.gcd (4*nn) (m^2)))
    (e : nn*f = m^2*l) (q : b^2 ∣ nn*(m^2*nn+4)) :
    IsCoprime m b ∧ b^2 ∣ 4*l := by
  have bn : b ∣ nn := sf.dvd_of_squarefree_of_mul_dvd_mul_left (by rw [← sq]; exact q)
  have d : b^2 ∣ 4*nn := by
    rw [show nn*(m^2*nn+4) = m^2*nn^2 + 4*nn by ring] at q
    exact (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd bn 2) (m^2))).mp q
  have cp : IsCoprime m b := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    apply Nat.isUnit_iff.mp
    apply co
    apply Int.dvd_gcd
    · rw [Nat.cast_mul,← sq]
      exact (pow_dvd_pow_of_dvd (Int.gcd_dvd_right m b) 2).trans d
    · rw [Nat.cast_mul,← sq]
      exact pow_dvd_pow_of_dvd (Int.gcd_dvd_left m b) 2
  refine ⟨cp,(cp.symm.pow («n»:=2)).dvd_of_dvd_mul_left ?_⟩
  rw [mul_left_comm,← e,← mul_assoc]
  exact dvd_mul_of_dvd_left d _

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem compare_aux {m nn f l v t : ℤ}
    (np : 0 < nn) (fp : 0 < f) (lp : 0 < l) (vp : 2 ≤ v)
    (index : v^2*l ≤ nn) (mass : nn*f = m^2*l)
    (lower : f*(m^2*nn+3 - f*l) ≤ 2*t)
    (upper : 4*f ≤ m^2 → 4*l ≤ nn → t ≤ f^2*nn) : False := by
  have le : 4*l ≤ nn := (mul_le_mul_of_nonneg_right
    (show 4 ≤ v^2 by nlinarith) lp.le).trans index
  have small : 4*f ≤ m^2 := by
    apply le_of_mul_le_mul_left _ np
    linear_combination 4*mass + m^2*le
  have sl : f*l ≤ f*nn := mul_le_mul_of_nonneg_left (by omega) fp.le
  have t0 := upper small le
  have e : m^2*nn+3 - f*l ≤ 2*f*nn := by
    apply le_of_mul_le_mul_left _ fp
    linear_combination lower + 2*t0
  nlinarith only [sl,e,mul_le_mul_of_nonneg_right small np.le,mul_pos fp np]

theorem commutative_of_row_bounds (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (mass : N * (F : ℤ) = m^2*P)
    (bounded : ∀ j : L, A j = 0 → g j ≠ 0 → IsCoprime m (B j) ∧ B j ^ 2 ≤ 4 * P) :
    IsMulCommutative (GrothendieckRing C) := by
  apply (commutative_iff_multiplicity_free p).mpr
  intro l
  rw [vacuum_induction]
  by_contra! v
  obtain ⟨le,lp⟩ := h.lifted_index irr l v
  refine compare_aux h.mass_positive (by exact_mod_cast W.positive h : (0:ℤ) < F)
    lp (by exact_mod_cast (show 2 ≤ vacuum l from v) : (2:ℤ) ≤ vacuum l)
    le mass (W.pure_estimate h mass) ?_
  intro small cap
  exact W.pure_distance h mass small fun j a nz =>
    ⟨(bounded j a nz).1,(bounded j a nz).2.trans cap⟩

theorem commutative_of_shared (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (sf : Squarefree ((M)+4)) (co : Squarefree (Int.gcd (4*N) (m^2))) :
    IsMulCommutative (GrothendieckRing C) := by
  obtain ⟨U,mem⟩ := id h
  have mass := (W.square_coefficient_iff h mem).mp (W.square_coefficient h mem (W.extreme h sf))
  apply W.commutative_of_row_bounds h irr mass
  intro j a _
  obtain ⟨cp,d⟩ := shared_aux sf co mass (W.pure_dvd h j a)
  have lp : 0 < P := by
    have fp : (0:ℤ) < F := by exact_mod_cast W.positive h
    exact pos_of_mul_pos_right (mass ▸ mul_pos h.mass_positive fp : 0 < m^2 * P) (sq_nonneg _)
  exact ⟨cp,Int.le_of_dvd (by positivity) d⟩

end Column
end Spectrum
open Spectrum
include h

omit [Fintype (SimpleClass (Center C))] in
/-- The common divisor can have arbitrarily many distinct prime factors.
Only a square factor in one of the two tests can obstruct this argument. -/
theorem commutative_of_shared_primes (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4))
    (co : Squarefree (Int.gcd (4*N) (m^2))) :
    IsMulCommutative (GrothendieckRing C) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  exact W.commutative_of_shared h irr sf co

end CatLib.IsNearIntegralAt
