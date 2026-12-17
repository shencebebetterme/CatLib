/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:08:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullLocalization
public import CatLib.FusionCategory.Frobenius.LocalEvaluation
public import CatLib.FusionCategory.Frobenius.ResidueSplitting
public import CatLib.FusionCategory.Frobenius.SpecializeColumns

/-! # Lemma 2.4 of Hexagon 2612.01644v2

For the diagonal colors of any complex modular category, on the open set
of full support the degree-one map is invertible over the local ring and
the transported multiplication admits a bimodule section.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj DeligneTensorProduct
open BraidCoinvariants ColoredBraid RingExtension
open scoped ScalarExtension CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace BraidCoinvariants.BaseColumns
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (m : Ideal (InvariantAlgebra X)) [m.IsMaximal]

local notation "L" => Localization.AtPrime m
local notation "F" => reduce C (localEvaluation X m)
local notation "A" => ofObj ℂ L X

/-- Specializing the localized product gives the same algebra as
taking the finite fiber. The comparison is the generator itself. -/
theorem separable_atPoint (h : GeneratedFreely X L) (D : FiberModel X m)
    (hi : IsIso D.generator) (he : IsConnectedEtaleAlgebraObject ℂ D.A) :
    letI := monObj X L h
    IsSeparableAlgebraObject A := by
  let := monObj X L h
  let g : (F).obj A ⟶ D.A := D.generator
  let : IsIso g := hi
  let : IsMonHom g :=
    isMonHom_generator X L m (localEvaluation X m) (localEvaluation_algebraMap X m) D h
  apply separable_of_etale (localEvaluation X m) (localEvaluation_detects X m)
  refine ⟨⟨?_, FullFiber.separable_of_iso g he.1.2⟩, ?_⟩
  · let := he.1.1
    constructor
    apply (cancel_mono g).mp
    rw [Category.assoc, IsMonHom.mul_hom, ← braiding_naturality_assoc, IsCommMonObj.mul_comm]
  · exact (LinearEquiv.ofBijective (Linear.rightComp ℂ (𝟙_ C) g)
      (by
        constructor
        · intro x y hxy
          exact (cancel_mono g).mp hxy
        · intro y
          exact ⟨y ≫ inv g, by change (y ≫ inv g) ≫ g = y; simp⟩)).finrank_eq.trans he.2

end BraidCoinvariants.BaseColumns

namespace FullFiber
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (nd : IsMugerNondegenerate M)

local notation "F" => color ℂ (ofFusion ℂ M M)
local notation "Q" => (⨁ F)

include r nd

/-- The two local conclusions together. The witness of freeness
transports the actual multiplication on the localized columns to Q,
so the section here splits that multiplication. -/
theorem lemma24 (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal] (ha : ¬ fullIdeal F ≤ m) :
    ∃ h : BaseColumns.GeneratedFreely Q (Localization.AtPrime m),
      letI := BaseColumns.monObj Q (Localization.AtPrime m) h
      IsSeparableAlgebraObject (ofObj ℂ (Localization.AtPrime m) Q) := by
  obtain ⟨hi, hl⟩ := modular_lagrangian M r nd m ha
  exact ⟨modular_free M r nd m ha, BaseColumns.separable_atPoint Q m _ (fiberModel Q m) hi hl.1⟩

end FullFiber
end CatLib.Frobenius
