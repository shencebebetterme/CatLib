/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:56:33 +08:00
-/
module

import CatLib.Classification.RankFive.RankFourModels

/-! # A transparent order-two quotient taking rank five to rank four -/

namespace Tests.RankFiveCondensation
open CategoryTheory CatLib CatLib.Deequivariantization
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5)
    {G : Type} [Group G] [Fintype G] (F : FDRep ℂ G ⥤ C)
    [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]
    (tr : ∀ V X, Centralizes X (F.obj V))
    (size : Nat.card G = 2)
    (four : letI := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
            Nat.card (SimpleClass (Modules F)) = 4)

include rank tr size four

example : AdmitsSphericalStructure C ∧
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C :=
  ⟨RankFive.spherical_of_transparent_two_rank_four rank F tr size four,
    RankFive.galois_pseudoUnitary_of_transparent_two_rank_four rank F tr size four⟩

example :
    letI := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
    ¬ IsIntegralFusion (C := Modules F) ℂ →
    ∀ e : Fin 4 ≃ SimpleClass (Modules F), e 0 = fusionUnitClass ℂ →
    fusionFPDim ℂ (e 1).rep = fusionFPDim ℂ (e 2).rep →
    fusionFPDim ℂ (e 1).rep = φ ∧ fusionFPDim ℂ (e 3).rep = φ ^ 2 := by
  let := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
  intro ni
  exact RankFour.Model.fibonacci_dimensions_of_eq
    (RankFive.fibonacci_of_nonintegral_quotient rank F tr size four ni)

#print axioms EquivariantObject.inductionGram
#print axioms EquivariantObject.rank_eq_of_fixes_simples
#print axioms RankFour.fixes_fibonacci_of_dim_five
#print axioms RankFour.Model.levelSix_fixes
#print axioms RankFour.Model.of_moved_braided
#print axioms RankFour.Model.fibonacci_dimensions_of_eq
#print axioms RankFive.spherical_of_transparent_two_rank_four
#print axioms RankFive.galois_pseudoUnitary_of_transparent_two_rank_four
#print axioms RankFive.models_of_transparent_two_rank_four
#print axioms RankFive.fibonacci_of_nonintegral_quotient

end Tests.RankFiveCondensation
