/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:41:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarEigen
public import CatLib.FusionCategory.Frobenius.ColorChains
public import CatLib.FusionCategory.Frobenius.CoefficientModule

/-! # The multigraded finite Hochschild module

The invariant scalar action is homogeneous for the content decomposition
on the actual invariant Hochschild complex. This identifies the module to
which the high-degree support argument of Proposition 3.1 applies.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory Limits BraidCoinvariants BraidCoinvariants.IndAlgebra
open Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C) (n : ℕ)
local notation "Q" => (⨁ F)
local notation "B" => total (⨁ F)
local notation "R" => InvariantAlgebra (⨁ F)
abbrev homologySpace : ModuleCat ℂ := (indComplex p B).homology n
local notation "H" => homologySpace F p n

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  homologyModule

theorem homology_smul_content {c d : I → ℕ} {r : R} {x : H}
    (hr : HasInvariantContent F c r) (hx : x ∈ space (onHomology F p n) d) :
    r • x ∈ space (onHomology F p n) (c+d) := by
  intro i
  rw [homology_smul, Pi.add_apply, pow_add]
  exact Bar.mapChains_eigen B (indRotation p) (scale F i) (scale_mul F i) n
    (a := scalarPoint Q r) (z := x) (scale_column F i hr) (hx i)

/-- The grading by content, with the scalar action used in the finiteness theorem. -/
def homologyGrading : ContentGrading F H :=
  grading (onHomology F p n) F (spans_homology_all F p n)
    (fun {_ _ _ _} => homology_smul_content F p n)

/-- A class is fixed by the c-projection exactly when it has weight c
under the individual color dilations. -/
theorem homogeneous_iff (c : I → ℕ) (z : H) :
    (homologyGrading F p n).project c z = z ↔
      ∀ i : I, onHomology F p n i z = (2 : ℂ) ^ c i • z := by
  change project _ (spans_homology_all F p n) c z = z ↔ z ∈ space (onHomology F p n) c
  constructor
  · intro h
    have e := project_mem _ (spans_homology_all F p n) c z
    rwa [h] at e
  · exact project_fixed _ (spans_homology_all F p n)

/-- After localization only the surjectivity test remains, in any fixed degree. -/
theorem high_degree_image {L : Type*} [AddCommGroup L] [Module R L] (f : L →ₗ[R] H)
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], ¬ fullIdeal F ≤ m →
      Function.Surjective (LocalizedModule.map m.primeCompl f)) :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) → ∀ z : H,
      (∀ i, onHomology F p n i z = (2 : ℂ) ^ c i • z) → z ∈ LinearMap.range f := by
  have : Module.Finite R H := homology_finite Q p n
  let := noetherian_invariants Q
  let := jacobson_invariants Q
  obtain ⟨h,hh⟩ := exists_power_smul_mem_range f (fullIdeal F) hloc
  obtain ⟨b,hb⟩ := (homologyGrading F p n).high_degree_mem (LinearMap.range f) h hh
  refine ⟨b,fun c hc z hz => ?_⟩
  have he := hb c hc z
  rwa [(homogeneous_iff F p n c z).mpr hz] at he

end CatLib.Frobenius.ColoredBraid.Dilation
