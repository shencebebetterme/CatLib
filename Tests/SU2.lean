/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:18:57 +08:00
-/
import CatLib.Models.SlTwo.SU2

/-! # Standalone use of the level-`k` modular and unitary categories

Only a natural number `k` is supplied. No structure constants, choices of
duals or coherence proofs are assumptions of the examples.
-/

noncomputable section
open CatLib CatLib.SlTwo CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : ℕ)

example : ModularTensorCategory ℂ (SU2 k) := inferInstance
example : UMTC (SU2.Hilbert k) := inferInstance
example : ModularTensorCategory ℂ (SU2.Hilbert k) := inferInstance
example : RigidCategory (SU2 k) := inferInstance
example : RigidCategory (SU2.Hilbert k) := inferInstance
example : MonoidalPreadditive (SU2.Hilbert k) := inferInstance
example : IsFusionCategory ℂ (SU2.Hilbert k) := inferInstance
example : (inferInstance : RigidCategory (SU2.Hilbert k)) = (SU2.unitaryModular k).rigid := rfl
example : (inferInstance : MonoidalCategory (SU2.Hilbert k)) = (SU2.unitaryModular k).monoidal := rfl
example : (inferInstance : BraidedCategory (SU2.Hilbert k)) = (SU2.unitaryModular k).braided := rfl
example : (SU2.forgetBases k).functor.Braided := inferInstance
example : (SU2.forgetBases k).functor.Linear ℂ := inferInstance
example (X : SU2.Hilbert k) :
    (SU2.forgetBases k).functor.map ((RibbonCategory.ribbon (C := SU2.Hilbert k)).θ.hom.app X) =
      (RibbonCategory.ribbon (C := SU2 k)).θ.hom.app ((SU2.forgetBases k).functor.obj X) :=
  SU2.forget_twist k X

example : Weight k ≃ SimpleClass (SU2 k) := SU2.labels k
example (a : Weight k) : Simple (SU2.line k a) := inferInstance
example (a b : Weight k) :
    SU2.line k a ⊗ SU2.line k b ≅ ⨁ fun i : {c // fusion k a b c = 1} => SU2.line k i.val :=
  SU2.tensorLines k a b
example (a b c : Weight k) :
    Module.finrank ℂ (SU2.line k c ⟶ SU2.line k a ⊗ SU2.line k b) = 1 ↔
      a.val + b.val + c.val ≤ 2*k ∧ Even (a.val + b.val + c.val) ∧
      a.val ≤ b.val + c.val ∧ b.val ≤ a.val + c.val ∧ c.val ≤ a.val + b.val := by
  rw [SU2.multiplicity, fusion_eq_one_iff]
example (V : SU2 k) : fusionFPDim ℂ V =
    ∑ a, Module.finrank ℂ (FusionChannels.Fiber V a) * qdim k a := (SU2.data k).fpDim_eq_sum V
example (a : Weight k) : fusionFPDim ℂ (SU2.line k a) =
    Real.sin (Real.pi * (a.val + 1 : ℝ) / (k + 2 : ℝ)) / Real.sin (Real.pi / (k + 2 : ℝ)) := by
  rw [SU2.line_fpDim, qdim_eq_div_sin]
example (a b : Weight k) :
    (sineMatrix k 0 0 : ℂ) *
      (RibbonCategory.ribbon (C := SU2 k)).sMatrix ℂ (SU2.labels k a) (SU2.labels k b) =
    ((Real.sqrt (2 / ((k : ℝ) + 2)) *
      Real.sin (Real.pi * ((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [SU2.normalizedS_eq, sineMatrix_def]
example :
    ((RibbonCategory.ribbon (C := SU2.Hilbert k)).sMatrix ℂ).submatrix
      (SU2.hilbertLabels k) (SU2.hilbertLabels k) = complexS k :=
  SU2.hilbert_sMatrix k

-- Boundary cases and a fusion space beyond the small-level models.
example : Nat.card (SimpleClass (SU2 0)) = 1 := SU2.rank 0
example : Nat.card (SimpleClass (SU2 17)) = 18 := SU2.rank 17
example : Module.finrank ℂ (SU2.line 9 6 ⟶ SU2.line 9 7 ⊗ SU2.line 9 5) = 1 := by
  rw [SU2.multiplicity]
  decide
example : Module.finrank ℂ (SU2.line 9 8 ⟶ SU2.line 9 7 ⊗ SU2.line 9 5) = 0 := by
  rw [SU2.multiplicity]
  decide

#print axioms SU2.data
#print axioms SU2.modular
#print axioms SU2.unitaryModular
#print axioms SU2.forgetBases
#print axioms RecouplingData.hilbertEquivalence_braided
#print axioms SU2.tensorLines
#print axioms SU2.realization
#print axioms SU2.multiplicity
#print axioms SU2.line_fpDim
#print axioms SU2.globalFPDim
#print axioms SU2.trace_line
#print axioms SU2.twist_line
#print axioms SU2.sMatrix_eq
#print axioms SU2.normalizedS_eq
#print axioms SU2.hilbert_sMatrix
