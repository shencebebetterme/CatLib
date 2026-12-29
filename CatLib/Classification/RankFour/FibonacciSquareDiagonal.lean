/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:46:02 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareBraided

/-! # The diagonal simple of a square of Fibonacci factors

The diagonal simple is the tensor product of the two generators. Its
twist is trivial exactly when the factors have opposite braidings up to
linear equivalence. In that case the unit and the diagonal have the
dimension required of a Lagrangian algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.SquareFactors
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (P : SquareFactors C)

theorem third_simple : Simple ((P.index 1).rep ⊗ (P.index 2).rep) :=
  simple_tensorProduct P.exact_pair.2 ((P.first.simple_rep _).mpr (.inr rfl))
    ((P.second.simple_rep _).mpr (.inr rfl))

/-- The label 3 in the table is the product of the two generators. -/
def third_iso : (P.index 3).rep ≅ (P.index 1).rep ⊗ (P.index 2).rep := by
  let := P.third_simple
  have pos : 0 < categoryTable ℂ P.index 1 2 3 := by rw [P.table]; decide
  apply Classical.choice
  obtain ⟨f,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let := isIso_of_hom_simple nz
  exact ⟨asIso f⟩

theorem generatorFPDim (a : Fin 4) (ha : a = 1 ∨ a = 2) : fusionFPDim ℂ (P.index a).rep = φ := by
  have t := (P.fibonacci a ha).generatorFPDim
  rw [(P.factor a ha).fpDim_obj] at t
  rw [← P.generator a ha, fusionFPDim_iso ℂ ((P.factor a ha).underlyingRepIso _)]
  exact t

theorem thirdFPDim : fusionFPDim ℂ (P.index 3).rep = φ ^ 2 := by
  rw [fusionFPDim_iso ℂ P.third_iso,fusionFPDim_tensor,P.generatorFPDim 1 (.inl rfl),
    P.generatorFPDim 2 (.inr rfl),pow_two]

include P in
theorem globalFPDim : fusionGlobalFPDim (C := C) ℂ = (2 + φ) ^ 2 := by
  rw [← ((exactFactorization_iff_dim _ _).mp P.exact_pair).2]
  unfold ClosedSimpleClasses.fpDim
  rw [P.left.globalFPDim_real,P.right.globalFPDim_real,pow_two]

theorem diagonal_square :
    (1 + fusionFPDim ℂ (P.index 3).rep) ^ 2 = fusionGlobalFPDim (C := C) ℂ := by
  rw [P.thirdFPDim,Real.goldenRatio_sq,P.globalFPDim]
  ring

variable [BraidedCategory C] (r : RibbonStructure C)

theorem centralizes : Centralizes (P.index 1).rep (P.index 2).rep := by
  let := BraidedFusionCategory.ofExisting ℂ C
  have h := disjoint_fibonacci P.left P.exact_pair.2
  exact h (x := P.index 1) (.inr rfl) _ ((P.second.simple_rep _).mpr (.inr rfl))

theorem third_twist :
    twistScalar ℂ r (P.index 3) = twistScalar ℂ r (P.index 1) * twistScalar ℂ r (P.index 2) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact central_pair_twist r _ _ _ P.centralizes P.third_iso

/-- This criterion permits arbitrary tensor forms of the factors. -/
theorem third_twist_eq_one_iff_reverse :
    twistScalar ℂ r (P.index 3) = 1 ↔
      @TensorCategory.IsBraidedEquivalent ℂ _ P.first.Category _ _ _ _ P.second.Category _ _ _ _
        (reverseBraiding P.first.Category) _ := by
  rw [P.third_twist,
    @Numbering.braided_iff _ _ _ _ (reverseBraiding P.first.Category) _ _ _
      P.left P.right (P.first.restrictRibbon r).reverse (P.second.restrictRibbon r),
    reverseRibbon_twist_over ℂ (P.first.restrictRibbon r)]
  have a : twistScalar ℂ (P.first.restrictRibbon r) (P.left.label 1) = twistScalar ℂ r (P.index 1) :=
    P.factor_twist r 1 (.inl rfl)
  have b : twistScalar ℂ (P.second.restrictRibbon r) (P.right.label 1) = twistScalar ℂ r (P.index 2) :=
    P.factor_twist r 2 (.inr rfl)
  rw [a,b]
  refine ⟨fun h => inv_eq_of_mul_eq_one_right h,fun h => ?_⟩
  rw [← h,mul_inv_cancel₀ ((P.primitive r 1 (.inl rfl)).ne_zero (by decide))]

end CatLib.Fibonacci.SquareFactors
