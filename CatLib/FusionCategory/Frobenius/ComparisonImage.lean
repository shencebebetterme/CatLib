/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:26:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoefficientModule
public import CatLib.FusionCategory.Frobenius.OrdinaryScalars
public import CatLib.FusionCategory.Frobenius.InvariantLocalization

/-! # The comparison cokernel for the third invariant homology

The actual image is an invariant-ring submodule. Thus one may test
surjectivity on residue fibers off the closed locus to deduce a uniform
annihilator for the cokernel in the period argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (X : C) (p : PivotalStructure C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
abbrev thirdSpace : ModuleCat ℂ := (indComplex p B).homology 3
local notation "H" => thirdSpace X p
local notation "φ" => Bar.mapThree (total X) (indRotation p)

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind

section
attribute [local instance] homologyModule

theorem comparison_smul (r : R) (y : (Bar.ordinaryWindow B ℂ).homology) :
    r • (φ y) = φ (ShortComplex.homologyMap (Bar.ordinaryAction B ℂ (scalarPoint X r)) y) := by
  rw [homology_smul, ← ModuleCat.comp_apply, ← Bar.mapThree_scalar, ModuleCat.comp_apply]

/-- Image of the ordinary comparison, with its invariant scalar action. -/
def comparisonImage : Submodule R H where
  carrier := LinearMap.range (φ).hom
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := by
    rintro r _ ⟨y,rfl⟩
    exact ⟨_, (comparison_smul X p r y).symm⟩

theorem comparison_cokernel_finite : Module.Finite R (H ⧸ comparisonImage X p) := by
  have : Module.Finite R H := homology_finite X p 3
  infer_instance

/-- Uniform annihilator from surjectivity of the actual image after localization. -/
theorem comparison_power (a : Ideal R)
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], ¬ a ≤ m →
      Function.Surjective (LocalizedModule.map m.primeCompl (comparisonImage X p).subtype)) :
    ∃ h : ℕ, ∀ r ∈ a ^ h, ∀ z : H, r • z ∈ LinearMap.range (φ).hom := by
  let := noetherian_invariants X
  let := jacobson_invariants X
  have : Module.Finite R H := homology_finite X p 3
  obtain ⟨h,hh⟩ := exists_power_smul_mem_range (comparisonImage X p).subtype a hloc
  refine ⟨h,fun r hr z => ?_⟩
  have hz := hh r hr z
  rw [Submodule.range_subtype] at hz
  exact hz

/-- It suffices to test the image after passing to residue fields. -/
theorem comparison_power_of_fiber (a : Ideal R)
    (hfib : ∀ (m : Ideal R) [m.IsMaximal], ¬ a ≤ m →
      Function.Surjective (LinearMap.baseChange (R ⧸ m) (comparisonImage X p).subtype)) :
    ∃ h : ℕ, ∀ r ∈ a ^ h, ∀ z : H, r • z ∈ LinearMap.range (φ).hom := by
  have : Module.Finite R H := homology_finite X p 3
  exact comparison_power X p a fun m _ hm =>
    localized_surjective_of_fiber _ m (hfib m hm)

end
end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
