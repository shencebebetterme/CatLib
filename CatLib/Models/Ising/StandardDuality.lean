/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:43:46 +08:00
-/
module

public import CatLib.Models.Ising.UnitaryModular
public import CatLib.Models.GradedHilbert.StandardLines

/-! # Standard solutions for the simple Ising lines -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.GradedHilbert
namespace CatLib.Ising

/-- The simple ribbon dimension has strictly positive real part. -/
theorem dimension_re_pos (a : Label) : 0 < (dimension a).re := by
  obtain ⟨d, hd, eq⟩ := dimension_positive a
  simpa only [eq, Complex.ofReal_re] using hd

/-- The simple ribbon dimension equals its real part. -/
theorem ofReal_re_dimension (a : Label) : ((dimension a).re : ℂ) = dimension a := by
  obtain ⟨d, _, eq⟩ := dimension_positive a
  simp [eq]

/-- The positive real dimension is the reciprocal of the vacuum recoupling coefficient. -/
theorem dimension_re_mul_F (a : Label) :
    ((dimension a).re : ℂ) * recoupling.F a a a a channels.unit channels.unit = 1 := by
  rw [ofReal_re_dimension]
  exact dimension_mul_F a

/-- The square of every simple label contains the tensor unit. -/
theorem vacuum_channel (a : Label) : channels.allows a a channels.unit := (selfDual a a).trans (by simp)

/-- The unnormalized self-pairing uses the raw vacuum-channel cup and cap of the
Ising recoupling. -/
abbrev hilbertLinePairing (a : Label) :
    ExactPairing (C := HilbertCategory) (GradedHilbert.line a) (GradedHilbert.line a) :=
  Recoupled.linePairing recoupling a (vacuum_channel a) (right_ne_zero_of_mul_eq_one (dimension_mul_F a))

/-- The standard self-pairing of the simple Ising line of label `a`.
It gives the cup and cap equal squared lengths, both the positive ribbon dimension. -/
@[instance_reducible] def standardLinePairing (a : Label) :
    ExactPairing (C := HilbertCategory) (GradedHilbert.line a) (GradedHilbert.line a) :=
  Recoupled.normalizedLinePairing recoupling RankThree.ising_associator_real a (vacuum_channel a)
    (dimension a).re (dimension_re_pos a) (dimension_re_mul_F a)

/-- The standard cup is the raw line cup divided by the positive square root of its dimension. -/
theorem standardLinePairing_coevaluation (a : Label) :
    (standardLinePairing a).coevaluation' =
      (Real.sqrt (dimension a).re : ℂ)⁻¹ • (hilbertLinePairing a).coevaluation' :=
  (Recoupled.normalizedLinePairing_maps recoupling RankThree.ising_associator_real a (vacuum_channel a)
    (dimension a).re (dimension_re_pos a) (dimension_re_mul_F a)).1

/-- The standard cap is the raw line cap multiplied by the positive square root of its dimension. -/
theorem standardLinePairing_evaluation (a : Label) :
    (standardLinePairing a).evaluation' =
      (Real.sqrt (dimension a).re : ℂ) • (hilbertLinePairing a).evaluation' :=
  (Recoupled.normalizedLinePairing_maps recoupling RankThree.ising_associator_real a (vacuum_channel a)
    (dimension a).re (dimension_re_pos a) (dimension_re_mul_F a)).2

/-- The two dagger closures agree on all endomorphisms of the line. -/
theorem standardLinePairing_isStandard (a : Label) : DualitySolution.IsStandard (standardLinePairing a) :=
  (Recoupled.normalizedLinePairing_standard recoupling RankThree.ising_associator_real a (vacuum_channel a)
    (dimension a).re (dimension_re_pos a) (dimension_re_mul_F a)).1

/-- Closing any endomorphism with the normalized pair computes the published ribbon trace. -/
theorem standardLinePairing_trace (a : Label)
    (f : (show HilbertCategory from GradedHilbert.line a) ⟶ GradedHilbert.line a) :
    DualitySolution.cupClosure (standardLinePairing a) f =
        ((RibbonCategory.ribbon (C := HilbertCategory)).trace f).asHom ∧
      DualitySolution.capClosure (standardLinePairing a) f =
        ((RibbonCategory.ribbon (C := HilbertCategory)).trace f).asHom :=
  Recoupled.normalizedLinePairing_trace recoupling RankThree.ising_associator_real ribbon a (vacuum_channel a)
    (dimension a).re (dimension_re_pos a) (dimension_re_mul_F a)
    (by rw [ofReal_re_dimension]; exact trace_line a) f

/-- Both dagger closures of every endomorphism of a simple Ising line
compute its positive ribbon trace with the same standard self-pairing. -/
theorem hilbert_standard_line (a : Label) :
    let L : HilbertCategory := GradedHilbert.line a
    ∃ q : ExactPairing L L, DualitySolution.IsStandard q ∧ ∀ f : L ⟶ L,
      DualitySolution.cupClosure q f = ((RibbonCategory.ribbon (C := HilbertCategory)).trace f).asHom ∧
      DualitySolution.capClosure q f = ((RibbonCategory.ribbon (C := HilbertCategory)).trace f).asHom :=
  ⟨standardLinePairing a, standardLinePairing_isStandard a, standardLinePairing_trace a⟩

end CatLib.Ising
