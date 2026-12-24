/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:35:03 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.RowNorm

/-! # The pure part of the square in the equality case -/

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

theorem norm_z (mass : N * (F : ℤ) = m^2*P) :
    ∑ j : L, g j ^ 2 = 1 + (F : ℤ) * ((M)+2) := by
  obtain ⟨U,mem⟩ := h
  have t := W.square_matrix (show IsNearIntegralAt ℂ ρ from ⟨U,mem⟩)
    mem mass z z (W.generates mem) (W.generates mem)
  have q := W.masses (show IsNearIntegralAt ℂ ρ from ⟨U,mem⟩)
  rw [q.1,q.2,ite_eq_left rfl] at t
  have np := mass_positive (show IsNearIntegralAt ℂ ρ from ⟨U,mem⟩)
  apply mul_left_cancel₀ np.ne'
  simp_rw [sq (g _)]
  linear_combination t - ((M)+2)*mass

theorem scaled_coefficient (mass : N * (F : ℤ) = m^2*P)
    (j : L) (ne : j ≠ u) (nz : g j ≠ 0) :
    m * g j = (F : ℤ) * B j := by
  obtain ⟨U,mem⟩ := id h
  have hz := W.generates mem
  have e := W.square_coefficient h mem (W.extreme_of_mass h mass) j
  have h0 := (U.tensorPreimage (Center.forget C)).centralizer.mul z z j hz hz
    (by dsimp only at nz; exact_mod_cast nz)
  rw [ite_eq_right ne.symm,sub_zero,ite_eq_left h0] at e
  apply mul_left_cancel₀ h.mass_positive.ne'
  linear_combination m*e - B j*mass

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem term_aux {a b v f w m : ℤ} (mp : 0 < m) (pos : 0 ≤ w)
    (eq : m*v = f*b) (e : b = 0 ∨ m*a-b = 0 ∨ b = m*a-b)
    (aw : m*a-b = 0 → w = a^2) :
    2*v^2 ≤ f*(v*a) + f^2*w := by
  have wp := mul_nonneg (sq_nonneg f) pos
  rcases e with h|h|h
  · rw [h,mul_zero] at eq
    have q := (mul_eq_zero.mp eq).resolve_left mp.ne'
    simpa [q] using wp
  · rw [aw h]
    have q : v = f*a := by
      apply mul_left_cancel₀ mp.ne'
      linear_combination eq - f*h
    rw [q]
    exact le_of_eq (by ring)
  · have q : 2*v = f*a := by
      apply mul_left_cancel₀ mp.ne'
      linear_combination 2*eq + f*h
    linear_combination wp + v*q

theorem pure_estimate (mass : N * (F : ℤ) = m^2*P) :
    (F : ℤ) * ((M)+3 - F * P) ≤ 2 * ps := by
  obtain ⟨π,s⟩ := W.signed
  have term (j : L) : 2 * g j ^ 2 ≤
      (F : ℤ) * (g j * A j) + (F : ℤ)^2 * weight ρ (π j) +
      2 * (if A j = 0 then g j ^ 2 else 0) + (if u = j then 2 else 0) := by
    have wp : 0 ≤ weight ρ (π j) := by rw [weight_eq]; split <;> positivity
    have gp : 0 ≤ g j := Int.natCast_nonneg _
    have ap := ordinary_nonneg (ρ:=ρ) j
    by_cases ju : u = j
    · have eq : g j = 1 := by
        rw [← ju]
        dsimp only
        rw [fusionMultiplicity_unit,W.self_dual,ite_eq_left rfl]
      rw [ite_eq_left ju,eq,one_pow,mul_one]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right ju,add_zero]
    by_cases a : A j = 0
    · rw [ite_eq_left a]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right a,mul_zero,add_zero]
    by_cases nz : g j = 0
    · rw [nz,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
      positivity
    have pa := ap.lt_of_ne (Ne.symm a)
    apply term_aux W.mp wp (W.scaled_coefficient h mass j (Ne.symm ju) nz)
      (W.extreme_of_mass h mass j pa)
    intro c
    obtain ⟨aa,v⟩ := W.pair_of_pos h _ _ (s j) pa
    rw [weight_eq,← v,c,ite_eq_left rfl,← aa]
  have e := sum_le_sum (s:=univ) fun j _ => term j
  rw [← mul_sum,W.norm_z h mass,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,Equiv.sum_comp π (weight ρ),
    sum_ite_eq,ite_eq_left (mem_univ _),(W.product_masses h z).1,
    (W.masses h).1,(W.masses h).2] at e
  linear_combination e

end Column
end Spectrum
end CatLib.IsNearIntegralAt
