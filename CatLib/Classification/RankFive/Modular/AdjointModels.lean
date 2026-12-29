/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:15:16 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointRecognition
public import CatLib.FusionCategory.Grothendieck.ConjugateRealization
public import CatLib.Models.WZW.SpecialLinearThree.Adjoint
public import CatLib.NumberTheory.PrimitiveAutomorphism

/-! # All oriented adjoint A₂ models at level four

Conjugating the scalar action on the integral sector of the quantum
group category retains the braiding, twist and all coherence maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter FusionTable TensorCategory
open WZW.SpecialLinearThree
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

abbrev laws := RankFive.table_laws .adjointSU3Level4
abbrev BraidedModel := BraidedRealization.{1,0,0} ℂ laws
abbrev RibbonModel := RibbonRealization.{1,0,0} ℂ laws

/-- The orientation is intrinsic because the pivot is unique. -/
def canonicalRibbon (M : BraidedModel) : RibbonStructure M.C := (ribbon M.table_eq).some

def braidedInvariant (M : BraidedModel) : ℂ := twistScalar ℂ (canonicalRibbon M) (M.labels 3)

def ribbonInvariant (M : RibbonModel) : ℂ := twistScalar ℂ M.ribbon (M.labels 3)

theorem braidedInvariant_forget (M : RibbonModel) :
    braidedInvariant M.toBraidedRealization = ribbonInvariant M := by
  let := unique_pivot M.table_eq
  let := RibbonStructure.subsingleton_of_unique_pivot M.C
  exact congrArg (fun r => twistScalar ℂ r (M.labels 3)) (Subsingleton.elim _ _)

def standard : RibbonModel :=
  RibbonRealization.ofTable ℂ laws Integral integralLabels integral_table integralRibbon

def model (σ : ℂ ≃+* ℂ) : RibbonModel := standard.conjugate σ

theorem model_twist (σ : ℂ ≃+* ℂ) :
    ribbonInvariant (model σ) = σ (ribbonInvariant standard) :=
  standard.conjugate_twistScalar σ 3

theorem primitive_parameter (M : RibbonModel) : IsPrimitiveRoot (ribbonInvariant M) 7 := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact primitive M.table_eq M.ribbon

theorem realizes {z : ℂ} (hz : IsPrimitiveRoot z 7) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ribbonInvariant (model σ.toRingEquiv) = z := by
  obtain ⟨σ,hσ⟩ := (primitive_parameter standard).exists_aut hz
  exact ⟨σ,(model_twist _).trans hσ⟩

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
include h

theorem ribbon_invariant_iff (M : RibbonModel) :
    IsRibbonEquivalent ℂ r.θ M.ribbon.θ ↔ twistScalar ℂ r (e 3) = ribbonInvariant M := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact ribbon_iff h M.table_eq r M.ribbon

theorem ribbon_model_iff (σ : ℂ ≃+* ℂ) :
    IsRibbonEquivalent ℂ r.θ (model σ).ribbon.θ ↔
      twistScalar ℂ r (e 3) = σ (ribbonInvariant standard) := by
  rw [ribbon_invariant_iff h r (model σ),model_twist]

/-- Every ribbon realization is equivalent to a field conjugate of the integral sector. -/
theorem ribbon_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsRibbonEquivalent ℂ r.θ (model σ.toRingEquiv).ribbon.θ := by
  obtain ⟨σ,v⟩ := (primitive_parameter standard).exists_aut (primitive h r)
  exact ⟨σ,(ribbon_model_iff h r _).mpr v.symm⟩

end CatLib.AdjointThreeFour
