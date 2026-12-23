/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:02:43 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Centralizer
public import CatLib.FusionCategory.NearIntegral.Squarefree
public import CatLib.FusionCategory.NearIntegral.CentralizingObjects

/-! # Dominance and fullness on fusion subcategories of the center -/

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
variable (W : Column ρ p m z) {S : ClosedSimpleClasses ℂ C}
  (mem : ∀ i, S.mem i ↔ i ≠ ρ)
local notation "T" => S.tensorPreimage (Center.forget C)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
include mem

variable (E : ClosedSimpleClasses ℂ (Center C))

omit mem [Fintype (SimpleClass (Center C))] in
include h in
/-- A single occurrence of the exceptional object forces dominance. -/
theorem dominant_of_occurs {i : L} (hi : E.mem i) (nz : coeff i ρ ≠ 0) :
    IsDominant (E.property.ι ⋙ Center.forget C) := by
  obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
  let := mono_of_nonzero_from_simple nf
  exact h.dominant_of_exceptional E ((E.simple_rep i).mpr hi) f

omit [Fintype (SimpleClass (Center C))] in
theorem dominant_of_not_le (outside : ¬ E ≤ T) :
    IsDominant (E.property.ι ⋙ Center.forget C) := by
  have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
  by_contra no
  apply outside
  intro i hi
  apply (preimage mem i).mpr
  exact of_not_not fun nz => no (dominant_of_occurs h E hi nz)

include W

theorem centralizer_dominant :
    IsDominant ((T).centralizer.property.ι ⋙ Center.forget C) := by
  apply dominant_of_occurs (show IsNearIntegralAt ℂ ρ from ⟨S,mem⟩) _ (W.generates mem)
  have mz : (coeff z ρ : ℤ) = m := (W.masses ⟨S,mem⟩).2
  have mp := W.mp
  omega

theorem full_lifts : FullOn (T).property :=
  fullOn_of_dominant_centralizer _ (W.centralizer_dominant mem)

/-- If the Galois unit is missing, the centralizer already sees the
exceptional generator. -/
theorem dominant_centralizer_of_missing (miss : ¬ E.mem z) :
    IsDominant (E.centralizer.property.ι ⋙ Center.forget C) := by
  apply dominant_of_not_le mem
  intro le
  apply miss
  exact (W.generated mem E).mp ((ClosedSimpleClasses.centralizer_antitone le).trans
    (E.doubleCentralizer_of_ambient_nondegenerate (isMugerNondegenerate_center ℂ)).le)

omit mem in
theorem full_of_missing (miss : ¬ E.mem z) (near : IsNearIntegralAt ℂ ρ) :
    FullOn E.property := by
  obtain ⟨S,s⟩ := near
  exact fullOn_of_dominant_centralizer _ (W.dominant_centralizer_of_missing s E miss)

/-- Any fusion subcategory outside the ordinary lifts that misses z
is a section of a braiding on the base. -/
theorem section_of_missing (outside : ¬ E ≤ T) (miss : ¬ E.mem z) :
    IsBraidingSection E.property :=
  section_of_dominant_pair E (dominant_of_not_le mem E outside)
    (W.dominant_centralizer_of_missing mem E miss)

theorem subcategory_alternative (bad : ¬ IsMulCommutative (GrothendieckRing C)) :
    E ≤ T ∨ (T).centralizer ≤ E := by
  rw [W.generated mem]
  by_contra! no
  have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
  have sec := W.section_of_missing mem E no.1 no.2
  apply bad
  apply h.commutative_of_central_lifts
  intro i _
  obtain ⟨b,_⟩ := sec.lift i.rep
  exact ⟨⟨i.rep,b⟩,⟨Iso.refl _⟩⟩

end Column
end Spectrum
end CatLib.IsNearIntegralAt
