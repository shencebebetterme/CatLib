/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:55:39 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Overlap

/-! # Pure exceptional constituents of the tensor square -/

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
local notation "S" => (r).sMatrix ℂ
local notation "g" => fun j : L => (fusionMultiplicity ℂ z.rep z.rep (SimpleClass.rep j) : ℤ)
include W


local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep


omit W in
private theorem mass_aux {J : Type*} [Fintype J] (a b : J → ℤ)
    (bp : ∀ j, 0 ≤ b j) (v w : J) (ne : v ≠ w) (av : a v = 1) (aw : a w = 1)
    (bv : b v = 1) (e : Equiv.Perm J) (ev : e v = w) (ew : e w = v)
    (ae : ∀ j, a j = a (e j))
    (zero : ∑ j, (if a j = 0 then (-1:ℤ) else 1) * b j * b (e j) = 0) :
    2 * b w ≤ ∑ j, if a j = 0 then (b j)^2 else 0 := by
  let c := fun j => if a j = 0 then (b j)^2 else 0
  let t := fun j => (if a j = 0 then (-1:ℤ) else 1) * b j * b (e j)
  have le (j : J) : 0 ≤ c j + c (e j) + 2 * t j := by
    dsimp only [c,t]
    rw [← ae j]
    split_ifs
    · nlinarith only [sq_nonneg (b j - b (e j))]
    · simp only [one_mul,zero_add];exact mul_nonneg (by decide) (mul_nonneg (bp j) (bp _))
  have H := sum_nonneg (s:=(univ.erase v).erase w) (fun j _ => le j)
  have e1 : (∑ j, (c j + c (e j) + 2 * t j)) = 2 * ∑ j, c j := by
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp e c,← mul_sum,show ∑ j, t j = 0 from zero]
    ring
  rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ w⟩)] at e1
  have e2 : c v + c (e v) + 2 * t v = 2*b w := by simp [c,t,ev,av,aw,bv]
  have e3 : c w + c (e w) + 2 * t w = 2*b w := by simp [c,t,ew,av,aw,bv]
  rw [e2,e3] at e1
  change 2 * b w ≤ ∑ j, c j
  omega

include h

/-- The part of z² restricting entirely to exceptional multiples contributes
at least twice the cubic coefficient to the endomorphism dimension. -/
theorem pure_mass : 2 * (F : ℤ) ≤ ∑ j : L, if A j = 0 then (g j)^2 else 0 := by
  obtain ⟨π,p₁,pz,ae,move⟩ := W.signed_rows h
  have ne : (u) ≠ z := fun eq => W.nontrivial (by rw [← eq];exact unit (p:=p))
  have au : A (u) = 1 := (W.independent (b:=B (u)) (d:=0) (by
    rw [← decomp h p (u)];simpa using unit (p:=p) (C:=C))).1
  exact mass_aux (A) (g) (fun _ => Int.natCast_nonneg _) (u) z ne au (W.masses h).1
    (by rw [fusionMultiplicity_unit,W.self_dual,ite_eq_left rfl]) π p₁ pz ae
    (W.signed_overlap h move)

end Column
end Spectrum
end CatLib.IsNearIntegralAt
