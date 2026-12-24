/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:11:08 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.MugerMass

/-! # Pure multiplicities in the nondegenerate centralizer -/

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
include mem nd

theorem pure_factor_codegree (i : L) (hi : (H).mem i) (a : A i = 0) :
    P * B i ^ 2 ∣ Q := by
  have hm := ((V).nondegenerate_centralizer_iff nd).mpr (isMugerNondegenerate_center ℂ)
  have w := (H).subcategory_codegree hm (r) ⟨i,hi⟩
  simp_rw [W.dim_eq] at w
  have e : D i = B i * x := by rw [show D i = _ from decomp h p i,a]; simp
  have nz := W.nz i
  rw [e] at nz
  obtain ⟨nb,nx⟩ := mul_ne_zero_iff.mp nz
  have eq := W.centralizer_dimension mem nd
  have ng := sphericalGlobalDimension_ne_zero p W.hs
  have np := (mul_ne_zero_iff.mp (eq.symm.trans_ne (pow_ne_zero 2 ng))).1
  have d : G = x * R := by
    rw [h.pivotal_global]
    linear_combination W.prod
  apply dvd_cast
  · exact mul_ne_zero (by exact_mod_cast np) (pow_ne_zero 2 (by exact_mod_cast nb))
  have v := W.radical_square
  rw [← v,Int.cast_mul,Int.cast_pow]
  rw [d,mul_pow] at eq
  change IsIntegral ℤ ((∑ j : HL, D j.val ^ 2) / D i ^ 2) at w
  rw [e] at w
  convert w using 1
  field_simp
  linear_combination eq

omit mem nd W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem remove_delta {m nn l b : ℤ} (odd : Odd nn) (sf : Squarefree (m^2*nn+4))
    (db : b^2 ∣ nn) (dl : l ∣ 2*nn^2) (dq : l*b^2 ∣ nn*(m^2*nn+4)) :
    l*b^2 ∣ nn := by
  have om : Odd m := by
    by_contra bad
    obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp bad
    have v : IsUnit (2:ℤ) := sf 2 ⟨k^2*nn+1,by rw [hk]; ring⟩
    norm_num [Int.isUnit_iff] at v
  have cp : IsCoprime nn 2 := by
    obtain ⟨k,e⟩ := odd
    exact ⟨1,-k,by linear_combination e⟩
  have cn : IsCoprime nn (m^2*nn+4) := by
    obtain ⟨v,y,e⟩ : IsCoprime nn 4 := by convert cp.pow_right («n»:=2) using 1; norm_num
    exact ⟨v-y*m^2,y,by linear_combination e⟩
  have ct : IsCoprime 2 (m^2*nn+4) := by
    obtain ⟨k,e⟩ := (show Odd (m^2) from om.pow).mul odd
    exact ⟨-k-2,1,by linear_combination e⟩
  have cl := (ct.mul_left (cn.pow_left (m:=2))).of_isCoprime_of_dvd_left dl
  exact (cl.mul_left (cn.of_isCoprime_of_dvd_left db)).dvd_of_dvd_mul_right dq

theorem pure_factor_divides (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    (i : L) (hi : (H).mem i) (a : A i = 0) :
    P * B i^2 ∣ N :=
  remove_delta odd sf (W.pure_square_divides h sf odd i a)
    (W.lift_mass_divides h mem nd) (W.pure_factor_codegree h mem nd i hi a)

local notation "g" => fun j : L => Z z j
local notation "ps" => (∑ j : L, if A j = 0 then g j ^ 2 else 0)

omit mem nd W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem norm_strict {m nn f l t : ℤ}
    (fp : 0 < f) (lp : 0 < l) (le : 3*l ≤ nn)
    (mass : nn*f = m^2*l) (lower : f*(m^2*nn+3 - f*l) ≤ 2*t) :
    m^2 < t := by
  have sm : f ≤ m^2 := by
    apply le_of_mul_le_mul_right _ lp
    rw [← mass,mul_comm f]
    exact mul_le_mul_of_nonneg_right (by omega) fp.le
  have e : 2*m^2 < m^2*nn+3-f*l := by
    nlinarith only [mul_le_mul_of_nonneg_right sm lp.le,
      mul_le_mul_of_nonneg_left (show 2+l ≤ nn by omega) (sq_nonneg m)]
  have q := e.trans_le (le_mul_of_one_le_left (by nlinarith)
    (show 1 ≤ f by omega))
  linarith

theorem pure_factor_index (sf : Squarefree (m^2*N+4)) (odd : Odd N) (le : 3*P ≤ N)
    {d : ℤ} (dp : 0 < d) (index : N = P*d)
    (i : L) (hi : (H).mem i) (a : A i = 0) : d ∣ B i ^ 2 := by
  have mass := (W.square_coefficient_iff h mem).mp (W.square_coefficient h mem (W.extreme h sf))
  have fp : (0:ℤ) < F := by exact_mod_cast W.positive h
  have lp : 0 < P :=
    pos_of_mul_pos_right (mass ▸ mul_pos h.mass_positive fp : 0 < m^2 * P) (sq_nonneg _)
  have eq : d*(F:ℤ) = m^2*1 := by
    apply mul_left_cancel₀ lp.ne'
    rw [← mul_assoc,← index,mass,mul_one,mul_comm]
  have bound (j : L) (hj : (H).mem j) (aj : A j = 0) : B j^2 ∣ d := by
    have w := W.pure_factor_divides h mem nd sf odd j hj aj
    rw [index] at w
    exact (mul_dvd_mul_iff_left lp.ne').mp w
  rcases W.scaled_denominator h mem mass dp eq bound i hi a with ok|bad
  · simpa using ok
  rw [one_pow,one_mul] at bad
  have w := norm_strict fp lp le mass (W.pure_estimate h mass)
  have bi : B i ≠ 0 := by
    intro e
    apply W.nz i
    rw [show D i = _ from decomp h p i,a,e]; simp
  have ul : 1 ≤ B i ^ 2 := by have := sq_pos_of_ne_zero bi; omega
  exact False.elim (w.not_ge ((le_mul_of_one_le_left ((sq_nonneg m).trans w.le) ul).trans bad))

end Column
end Spectrum
end CatLib.IsNearIntegralAt
