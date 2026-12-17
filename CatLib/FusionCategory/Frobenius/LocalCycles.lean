/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:47:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedHomology
public import CatLib.FusionCategory.Frobenius.LocalLift

/-! # Clearing denominators for the actual comparison in degree three

The local lifting condition can be stated directly on Hochschild chains.
It is equivalent to local containment of classes in the ordinary image.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory Limits BraidCoinvariants BraidCoinvariants.IndAlgebra
open Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C)
local notation "Q" => (⨁ F)
local notation "B" => total (⨁ F)
local notation "R" => InvariantAlgebra (⨁ F)
local notation "P" => Bimod.regular (Mon.mk (total (⨁ F)))
local notation "H" => homologySpace F p 3
local notation "φ" => Bar.mapThree (total (⨁ F)) (indRotation p)

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  homologyModule

/-- At each maximal ideal in the full-content open, clear one denominator
and lift the resulting cycle up to a boundary. -/
def LocalLifting : Prop :=
  ∀ (m : Ideal R) [m.IsMaximal], ¬ fullIdeal F ≤ m →
    ∀ x : ChainsThree B, Bar.boundary B (indRotation p) P 2 x = 0 →
      ∃ r ∉ m, Bar.Lifts B (indRotation p) (scalarPoint Q r) x

theorem localLifting_iff : LocalLifting F p ↔
    ∀ (m : Ideal R) [m.IsMaximal], ¬ fullIdeal F ≤ m →
      ∀ z : H, ∃ r ∉ m, r • z ∈ LinearMap.range (φ).hom := by
  constructor
  · intro h m hm ha z
    obtain ⟨x,hx,rfl⟩ := Bar.classThree_surjective B (indRotation p) z
    obtain ⟨r,hr,hu⟩ := h m ha x hx
    refine ⟨r,hr,?_⟩
    rw [homology_smul]
    exact (Bar.lifts_iff B (indRotation p) (scalarPoint Q r) x hx).mp hu
  · intro h m hm ha x hx
    obtain ⟨r,hr,hu⟩ := h m ha (Bar.classThree B (indRotation p) x hx)
    rw [homology_smul] at hu
    exact ⟨r,hr,(Bar.lifts_iff B (indRotation p) (scalarPoint Q r) x hx).mpr hu⟩

end CatLib.Frobenius.ColoredBraid.Dilation
