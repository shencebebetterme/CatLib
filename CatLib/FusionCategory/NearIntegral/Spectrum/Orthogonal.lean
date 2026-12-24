/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:42:50 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.RowNorm

/-! # Orthogonal rows after removing the contribution of the exceptional multiplicity -/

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
private theorem ortho_aux {J : Type*} [Fintype J] (w v t : J → ℤ)
    (m d e c a b l q s : ℤ) (dp : 0 < d)
    (wv : d * ((∑ k, w k*v k) - s) = e * (a*q + b*l + c*b*q))
    (wt : d * ∑ k, w k*t k = e * (a*m + b*1 + c*b*m))
    (vt : d * ∑ k, v k*t k = e * (l*m + q*1 + c*q*m))
    (tt : d * ∑ k, t k*t k = e * (1*m + m*1 + c*m*m)) :
    ∑ k, (m*w k - b*t k) * (m*v k - q*t k) = m^2 * s := by
  have p0 (k : J) : (m*w k - b*t k) * (m*v k - q*t k) =
      m^2 * (w k*v k) - m*q*(w k*t k) - m*b*(v k*t k) + b*q*(t k*t k) := by ring
  simp_rw [p0,sum_add_distrib,sum_sub_distrib,← mul_sum]
  apply mul_left_cancel₀ dp.ne'
  linear_combination m^2 * wv - m*q * wt - m*b * vt + b*q * tt

omit h in
theorem unit_slot (i : L) : Z i (u) = if i = z then 1 else 0 := by
  dsimp only
  rw [fusionMultiplicity_unit]
  have e : z = dual i ↔ i = z := by
    exact ⟨fun w => (fusionDualClass_involutive ℂ).injective
      (w.symm.trans W.self_dual.symm),fun w => by rw [w,W.self_dual]⟩
  rw [e]

variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => (U.tensorPreimage (Center.forget C)).centralizer
include mem

theorem reduced_dot (mass : N * (F : ℤ) = m^2*P) (i : L) (hi : (T).mem i) :
    N * ∑ k : L, Z i k * g k = m*P*(A i*m + B i*1 + m*N*B i*m) := by
  have e := W.square_matrix h mem mass i z hi (W.generates mem)
  rw [(W.masses h).1,(W.masses h).2] at e
  simpa only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq,
    mem_univ,ite_true,W.unit_slot] using e

theorem reduced_norm (mass : N * (F : ℤ) = m^2*P) :
    N * ∑ k : L, g k * g k = m*P*(1*m + m*1 + m*N*m*m) := by
  have e := W.reduced_dot h mem mass z (W.generates mem)
  rw [(W.masses h).1,(W.masses h).2] at e
  have q (k : L) : g k * g k = Z z k * g k := by
    rw [show g k = Z z k - (if u = k then 1 else 0) from rfl,sub_mul]
    by_cases a : u = k
    · subst k
      simp only [W.unit_slot,ite_true,sub_self,mul_zero]
    rw [ite_eq_right a,zero_mul,sub_zero]
  simpa only [q] using e

theorem orthogonal (mass : N * (F : ℤ) = m^2*P)
    (i j : L) (hi : (T).mem i) (hj : (T).mem j) :
    ∑ k : L, R i k * R j k = m^2 * (if i = j then 1 else 0) :=
  ortho_aux (Z i) (Z j) (g) m N (m*P) (m*N) (A i) (B i) (A j) (B j) _
    h.mass_positive (W.square_matrix h mem mass i j hi hj)
    (W.reduced_dot h mem mass i hi) (W.reduced_dot h mem mass j hj)
    (W.reduced_norm h mem mass)

end Column
end Spectrum
end CatLib.IsNearIntegralAt
