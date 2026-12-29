/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:43:38 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciModels
public import CatLib.Modular.Transitive.EvenModel

/-! # The oriented Fibonacci model inside SU(2) at level three

The inherited twist of the even object of weight two is precisely the
standard Fibonacci twist. This gives a ribbon equivalence with no change
of scalars. Conjugating the scalar action of the even category produces
all four orientations, including the Yang–Lee pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory FusionCenter Transitive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The actual subcategory on weights zero and two. -/
def evenThree : Fibonacci.Numbering (EvenPart 3) :=
  ⟨evenLabels 3,evenLabels_zero 3,even_three_square⟩

theorem even_three_twist :
    twistScalar ℂ (evenRibbon 3) (evenThree.label 1) = (Fibonacci.twist .tau : ℂ) :=
  (even_twist 3 1).trans (twist_fibonacci .tau)

/-- The orientation of the Racah model agrees with the given Fibonacci symbols. -/
theorem even_three_ribbon :
    TensorCategory.IsRibbonEquivalent ℂ (evenRibbon 3).θ Fibonacci.ribbon.θ :=
  (evenThree.ribbon_iff Fibonacci.standard (evenRibbon 3) Fibonacci.ribbon).mpr
    (even_three_twist.trans Fibonacci.standard_twist.symm)

theorem even_three_braided :
    TensorCategory.IsBraidedEquivalent ℂ (EvenPart 3) Fibonacci.Category :=
  (evenThree.ribbon_iff_braided (evenRibbon 3) Fibonacci.ribbon).mp even_three_ribbon

theorem even_three_pseudoUnitary : IsPseudoUnitary (EvenPart 3) :=
  evenThree.pseudoUnitary_iff.mpr even_three_braided.isTensorEquivalent

/-- Recognition with a prescribed change of complex scalar action. -/
theorem even_three_conjugate_iff {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (N : Fibonacci.Numbering C) (r : RibbonStructure C) (σ : ℂ ≃+* ℂ) :
    r.EquivalentAfterConjugation (evenRibbon 3) σ ↔
      twistScalar ℂ r (N.label 1) = σ (Fibonacci.twist .tau : ℂ) := by
  exact (N.conjugate_ribbon_iff evenThree r (evenRibbon 3) σ).trans
    (by rw [even_three_twist])

/-- Every nonpointed braided category of rank two is obtained by fixing
the level-three even category and changing its scalar action. -/
theorem exists_even_three_ribbon {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (rank : Nat.card (SimpleClass C) = 2) (np : ¬ IsPointedTensorCategory (C := C))
    (r : RibbonStructure C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPrimitiveRoot (σ (qPhase 3 1) ^ 2) 5 ∧
      r.EquivalentAfterConjugation (evenRibbon 3) σ.toRingEquiv := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci rank).mp np
  obtain ⟨σ,h,_⟩ := Fibonacci.exists_parameter (N.primitive r)
  exact ⟨σ,parameter_at_five σ,(even_three_conjugate_iff N r σ.toRingEquiv).mpr h.symm⟩

end CatLib.SlTwo.SU2
