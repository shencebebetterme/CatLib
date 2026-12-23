/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:04:41 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Dominance

/-! # Two tests for restrictions of the central forgetful functor -/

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

theorem dominant_iff :
    IsDominant (E.property.ι ⋙ Center.forget C) ↔ ¬ E ≤ T := by
  refine ⟨?_,dominant_of_not_le mem E⟩
  intro dom le
  obtain ⟨X,V,i,q,mi,ep⟩ := dom ρ.rep
  let := FusionCategory.projective ℂ ρ.rep
  let a := Projective.factorThru (𝟙 _) q
  have ne : a ≫ i ≠ 0 := by
    intro zero
    have e := (cancel_mono i).mp (zero.trans (Limits.zero_comp ..).symm)
    exact id_nonzero ρ.rep (by rw [← Projective.factorThru_comp (𝟙 ρ.rep) q,
      show Projective.factorThru (𝟙 _) q = 0 from e,zero_comp])
  have pos : 0 < Module.finrank ℂ (ρ.rep ⟶ (Center.forget C).obj X.obj) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,ne⟩
  rw [hom_finrank_image ℂ (Center.forget C)] at pos
  obtain ⟨j,_,p⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
  have xm := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right p)
  have y := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_left p)
  exact (mem ρ).mp (le (X.property j xm) ρ y) rfl

include W

omit mem in
theorem galois_mem_of_vacuum (near : IsNearIntegralAt ℂ ρ) {b : L}
    (inE : E.mem b) (ne : b ≠ u) (nz : vacuum b ≠ 0) : E.mem z := by
  by_contra miss
  have tr := (transversal_iff_fullOn ℂ E.isTensor).mpr (W.full_of_missing E miss near)
  have q := (transversal_iff_simple ℂ E).mp tr b inE ne
  rw [hom_finrank_symmetric ℂ,← vacuum_eq] at q
  exact nz q

omit mem in
theorem full_iff (near : IsNearIntegralAt ℂ ρ) :
    FullOn E.property ↔ ¬ E.mem z := by
  refine ⟨fun full hz => ?_,fun no => W.full_of_missing E no near⟩
  have ne : z ≠ u := fun e => W.nontrivial (by rw [e]; exact unit (p:=p))
  have tr := (transversal_iff_fullOn ℂ E.isTensor).mpr full
  have q := (transversal_iff_simple ℂ E).mp tr z hz ne
  rw [hom_finrank_symmetric ℂ,← vacuum_eq,W.vacuum_one] at q
  contradiction

/-- Without a braiding the dominant restrictions are exactly those
containing the Galois partner of the unit. -/
theorem dominant_iff_contains (nb : ¬ Nonempty (BraidedCategory C)) :
    IsDominant (E.property.ι ⋙ Center.forget C) ↔ E.mem z := by
  rw [dominant_iff mem]
  constructor
  · intro outside
    by_contra miss
    exact nb ⟨(W.section_of_missing mem E outside miss).braiding⟩
  intro hz le
  have nf := (W.full_iff _ ⟨S,mem⟩).mp (W.full_lifts mem)
  exact nf (le hz)

end Column
end Spectrum
end CatLib.IsNearIntegralAt
