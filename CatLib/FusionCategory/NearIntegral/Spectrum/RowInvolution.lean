/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:46:20 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.RowTwist

/-! # The involution on integral rows of the corrected fusion matrix -/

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
local notation "s" => fun i : L => (if A i = 0 then (-1:ℤ) else 1)
variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => (U.tensorPreimage (Center.forget C)).centralizer
include mem

theorem corrected_symm (mass : N * (F : ℤ) = m^2*P)
    (i j : L) (hi : (T).mem i) (hj : (T).mem j) :
    R i j = R j i := by
  have sy : Z i j = Z j i := by
    have e := simpleFusionMatrix_dual ℂ z
    rw [W.self_dual] at e
    exact congrArg (fun a : Matrix L L ℤ => a j i) e
  have w := (W.square_coefficient_iff h mem).mpr mass
  have a : N * g i = m*P*B i := (w i).trans (ite_eq_left hi)
  have b : N * g j = m*P*B j := (w j).trans (ite_eq_left hj)
  apply mul_left_cancel₀ h.mass_positive.ne'
  linear_combination B j*a - B i*b + N*m*sy

omit h in
theorem partner_mem (i j : L) (hi : (T).mem i) (ne : R i j ≠ 0) :
    (T).mem j := by
  have hz := W.generates mem
  by_contra bad
  have a : Z i j = 0 := by
    have q := of_not_not fun e => bad ((T).mul z i j hz hi e)
    simp only [q,Nat.cast_zero]
  have b : Z z j = 0 := by
    have q := of_not_not fun e => bad ((T).mul z z j hz hz e)
    simp only [q,Nat.cast_zero]
  have e : u ≠ j := fun w => bad (w ▸ (T).unit)
  exact ne (by rw [show R i j = m*Z i j - B i*g j from rfl,a,
    show g j = Z z j - if u = j then 1 else 0 from rfl,b,ite_eq_right e]; ring)

theorem partner_exists (mass : N * (F : ℤ) = m^2*P)
    (i : L) (hi : (T).mem i) (dv : m ∣ B i) :
    ∃ j : L, (T).mem j ∧ m ∣ B j ∧ θ j = θ i ∧ A j = A i ∧
      s i * B j = m * A i - B i ∧
      ∀ k, R i k = if j = k then m * s i else 0 := by
  obtain ⟨j,v,hv,e⟩ := W.integral_row h mem mass i hi fun k => dvd_mul_of_dvd_left dv _
  obtain ⟨t,a,b,sign⟩ := W.row_partner h i j v hv e
  have hj := W.partner_mem mem i j hi (by
    rw [e,ite_eq_left rfl]
    exact mul_ne_zero W.mp.ne' (by omega))
  have d : m ∣ B j := by
    have q : m ∣ v * B j := b.symm ▸ dvd_sub (dvd_mul_right _ _) dv
    rcases hv with rfl|rfl <;> simpa only [one_mul,neg_one_mul,dvd_neg] using q
  subst v
  exact ⟨j,hj,d,t,a,b,e⟩

theorem partner_swap (mass : N * (F : ℤ) = m^2*P)
    (i j : L) (hi : (T).mem i) (hj : (T).mem j) (dv : m ∣ B j)
    (e : ∀ k, R i k = if j = k then m * s i else 0) :
    ∀ k, R j k = if i = k then m * s j else 0 := by
  obtain ⟨l,_,_,_,_,_,el⟩ := W.partner_exists h mem mass j hj dv
  have a := W.corrected_symm h mem mass i j hi hj
  rw [e,el,ite_eq_left rfl] at a
  have li : l = i := by
    by_contra ne
    rw [ite_eq_right ne] at a
    exact (mul_ne_zero W.mp.ne' (show s i ≠ 0 by dsimp only; split <;> decide)) a
  exact li ▸ el

end Column
end Spectrum
end CatLib.IsNearIntegralAt
