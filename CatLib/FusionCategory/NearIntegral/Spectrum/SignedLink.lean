/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:55:53 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Filter
public import CatLib.FusionCategory.NearIntegral.Spectrum.Centralizer
public import CatLib.FusionCategory.Dimension.RibbonColumn

/-! # Galois comparison for the weighted columns of the ordinary lifts -/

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


omit W in
private theorem signed_matrix {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    {δ : ℂ} (e : δ^2 = ∑ i, ribbonSimpleDimension R i ^ 2) (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm (SimpleClass T), ∃ ε : SimpleClass T → ℂ,
      (∀ a, ε a = 1 ∨ ε a = -1) ∧ ∀ a i,
        σ (R.sMatrix ℂ i a / δ) = ε a * (R.sMatrix ℂ i (π a) / δ) :=
  ribbon_galois_signed_permutation ℂ R hm e σ

theorem signed_link :
    ∃ π : Equiv.Perm (SimpleClass (Center C)), ∀ i,
      (E i = D (π i) ∨ E i = -D (π i)) ∧
      ∀ j, (D z)^2 * W.σ (D i * S j i) = D (π i) * S j (π i) := by
  obtain ⟨π,ε,sign,t⟩ := signed_matrix (r)
    (centerRibbon_isModular p W.hs) W.square W.σ.toRingEquiv
  have w (i j : L) : D z * W.σ (S j i) = ε i * S j (π i) := by
    have e : W.σ (S j i / G) = ε i * (S j (π i) / G) := t i j
    rw [W.quotient,div_mul_eq_mul_div,mul_div_assoc,← map_div₀,e]
    have ng := sphericalGlobalDimension_ne_zero p W.hs
    field_simp
  refine ⟨π, fun i => ?_⟩
  have d := w i (u)
  simp only [sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq] at d
  constructor
  · rcases sign i with a|a <;> simp [d,a]
  intro j
  rw [map_mul,sq,mul_mul_mul_comm,d,w]
  rcases sign i with a|a <;> simp [a]

variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => U.tensorPreimage (Center.forget C)

include mem in
theorem ordinary_link (j : L) :
    (∑ i : L, if B i = 0 then D i * S j i else 0) =
      if (T).centralizer.mem j then (P : ℂ) * D j else 0 := by
  have h : IsNearIntegralAt ℂ ρ := ⟨U,mem⟩
  have w := ribbon_subcategory_sum (r) (T) j
  have we (i : L) : (if (T).mem i then D i ^ 2 else 0) = (weight ρ i : ℂ) := by
    rw [weight,preimage mem]
    split_ifs with a
    · rw [show D i = _ from decomp h p i]
      simp [a]
    simp
  have d (i : L) : ribbonSimpleDimensionOver ℂ (r) i = D i := W.dim_eq i
  simp only [d,we] at w
  simp only [preimage mem] at w
  simpa only [Int.cast_natCast, Nat.cast_eq_zero,Int.cast_sum] using w

end Column
end Spectrum
end CatLib.IsNearIntegralAt
