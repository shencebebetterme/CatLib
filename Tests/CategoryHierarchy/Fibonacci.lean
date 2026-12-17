/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 09:12:03 +08:00
-/
import CatLib.Models.Fibonacci.StandardDuality

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.Fibonacci

assert_not_exists CatLib.RankTwo.classification CatLib.RankThree.grothendieck_ring_classification
example : UMTC HilbertCategory := inferInstance
example : hilbertEquivalence.functor.Monoidal := inferInstance
example : hilbertEquivalence.functor.Linear ℂ := inferInstance
example : ((RibbonCategory.ribbon (C := HilbertCategory)).sMatrix ℂ).submatrix hilbertLabels hilbertLabels = S :=
  hilbert_sMatrix
example : S * S = (1 + dimension Label.tau ^ 2) • (1 : Matrix Label Label ℂ) := S_squared

example (a : Label) :
    (standardLinePairing a).coevaluation' =
        (Real.sqrt (dimension a).re : ℂ)⁻¹ • (hilbertLinePairing a).coevaluation' ∧
    (standardLinePairing a).evaluation' =
        (Real.sqrt (dimension a).re : ℂ) • (hilbertLinePairing a).evaluation' :=
  ⟨standardLinePairing_coevaluation a, standardLinePairing_evaluation a⟩

example (a : Label) (f : (show HilbertCategory from GradedHilbert.line a) ⟶ GradedHilbert.line a) :
    DualitySolution.cupClosure (standardLinePairing a) f = SphericalCategory.trace f :=
  (standardLinePairing_trace a f).1
