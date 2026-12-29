/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:03:46 +08:00
-/
module

public import CatLib.Classification.RankFive.MixedDimensions
public import CatLib.Classification.RankFive.DegenerateReduction
public import CatLib.Classification.Modular.BraidedCounts
public import CatLib.FusionCategory.BraidedResize
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-!
# Spherical and ribbon structures for arbitrary braidings through rank five

The nondegenerate case uses the signed character descent. For a
degenerate braiding the integral case has the positive pivot. In the
remaining case the transparent involution yields a rank-four quotient,
whose pseudo-unitary conjugate lifts back along equivariantization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory IntrinsicSphericalization FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace RankFive

private theorem conjugate_standard
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (rank : Nat.card (SimpleClass C) = 5) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C := by
  by_cases nd : IsMugerNondegenerate C
  · exact (spherical_and_pseudoUnitary_of_nondegenerate nd rank).2
  let := SimpleClass.fintype ℂ C
  by_cases int : IsIntegralFusion (C := C) ℂ
  · obtain ⟨s,h⟩ := pseudoUnitary_of_weaklyIntegral (int.isWeaklyIntegral ℂ)
    exact ⟨1,pseudoUnitary_conjugate_of_dimension 1 s h⟩
  rw [Nat.card_eq_fintype_card] at rank
  obtain ⟨m⟩ := mixed_of_nonintegral rank nd int
  exact (m.of_nonintegral int).1

/-- Every complex braided fusion category of rank five admits a
spherical structure and has a pseudo-unitary scalar conjugate. -/
theorem spherical_and_pseudoUnitary
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (rank : Nat.card (SimpleClass C) = 5) :
    AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C := by
  obtain ⟨D,c,b,⟨e⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  have rankD := (Nat.card_congr (SimpleClass.equivOfEquivalence e.equiv)).trans rank
  obtain ⟨σ,pu⟩ := conjugate_standard rankD
  let s := simpleDoubleDualIso (C := D) ℂ
  let t := simpleDoubleDualIso (C := C) ℂ
  have val := (pseudoUnitary_conjugate_iff_dimension σ s).mp pu
  rw [categoricalDimOfIso_equivalence ℂ s t e.equiv,fusionGlobalFPDim_equivalence ℂ e.equiv] at val
  have pos := pseudoUnitary_conjugate_of_dimension σ t val
  refine ⟨?_,σ,pos⟩
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  let := SimpleClass.fintype ℂ C
  exact spherical_of_pseudoUnitary pos

end RankFive

/-- A braiding on a complex fusion category of rank at most five
always extends to a ribbon structure, including degenerate braidings. -/
theorem LowRankModular.ribbon_of_rank_le_five
    {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (h : Nat.card (SimpleClass C) ≤ 5) : Nonempty (RibbonStructure C) := by
  by_cases low : Nat.card (SimpleClass C) ≤ 4
  · exact ribbon_through_four low
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨p,hp⟩ := (RankFive.spherical_and_pseudoUnitary (C := C) (by omega)).1
  exact ⟨ribbonOfSphericalPivot ℂ p hp⟩

end CatLib
