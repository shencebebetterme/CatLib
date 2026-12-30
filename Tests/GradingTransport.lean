/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:58:59 +08:00
-/
module

import CatLib.FusionCategory.Grading.CompositionBasis
import CatLib.FusionCategory.Grothendieck.RuleGradings
import CatLib.TensorCategory.Grothendieck.GradedImage

/-! # Grading transport without linearity or a common ground field -/

open CategoryTheory Limits CatLib CatLib.GrothendieckRing
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k l : Type*) [Field k] [Field l]
    {C D : Type*} [Category* C] [Category* D]

section
variable [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MultiringCategory k C] [Abelian D] [Linear l D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MultiringCategory l D] (F : C ⥤ D) [F.Monoidal]
local notation "Bc" => compositionPositiveBasis (C := C) k
local notation "Ed" => compositionPositiveBasis (C := D) l

-- A tensor equivalence of multiring categories preserves all coefficients.
-- No semisimplicity, rigidity, finite rank or algebraic closure is used.
example [F.IsEquivalence] (i j r : SimpleClass C) :
    let e := SimpleClass.equivOfEquivalence F.asEquivalence
    (Ed).coeff (e i) (e j) (e r) = (Bc).coeff i j r :=
  composition_coeff_equivalence k l F i j r

-- The homomorphism induced by the image of simple labels is the
-- underlying map of the canonical equivalence of universal groups.
example [F.IsEquivalence] :
    (universalGradingOfEquivalence k l F).toMonoidHom =
      universalGradingMap k l F (fun X _ => simple_obj F X) := rfl

-- Dominance is sufficient for surjectivity when simples stay simple.
example [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (sim : ∀ X, Simple X → Simple (F.obj X)) (dom : IsDominant F) :
    Function.Surjective (universalGradingMap k l F sim) :=
  universalGradingMap_surjective k l F sim dom

end

section
variable [IsAlgClosed k] [IsAlgClosed l] [FusionCategory k C] [FusionCategory l D]
    (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]

-- The identification from the rules and that from the actual functor agree.
example :
    PreservesFusionRules.universalGradingEquiv
      (PreservesFusionRules.of_tensor_equivalence k l F) =
      universalGradingOfEquivalence k l F := rfl

-- The same functor preserves FP dimensions, even without a linearity witness.
example (i : SimpleClass C) : fusionFPDim k i.rep = fusionFPDim l (F.obj i.rep) :=
  (PreservesFusionRules.fpDim (PreservesFusionRules.of_tensor_equivalence k l F) i).trans
    (fusionFPDim_iso l (SimpleClass.mapRepIso F i))

end

#print axioms ObjectCompositionSeries.map
#print axioms ObjectCompositionSeries.factors_map
#print axioms ObjectCompositionSeries.length_map
#print axioms ObjectCompositionSeries.count_factors_map
#print axioms ObjectCompositionSeries.map_equivalence
#print axioms PositiveBasis.Grading.comapLabels
#print axioms PositiveBasis.universalGradingMap
#print axioms PositiveBasis.universalGradingMap_degree
#print axioms PositiveBasis.universalGradingMap_id
#print axioms PositiveBasis.universalGradingMap_comp
#print axioms PositiveBasis.universalGradingMap_surjective
#print axioms PositiveBasis.lift_comapLabels
#print axioms PositiveBasis.gradingCongr
#print axioms PositiveBasis.universalGradingCongr
#print axioms PositiveBasis.universalGradingCongr_degree
#print axioms PositiveBasis.lift_universalGradingCongr
#print axioms fusionSemisimpleGradings
#print axioms compositionGrading
#print axioms fusionSemisimpleGradingEquiv
#print axioms fusionSemisimpleGradingEquiv_degree
#print axioms GrothendieckRing.coordinates_image
#print axioms GrothendieckRing.coordinates_image_ne_zero_iff
#print axioms GrothendieckRing.composition_coeff_image_ne_zero_iff
#print axioms GrothendieckRing.composition_coeff_image
#print axioms GrothendieckRing.composition_coeff_equivalence
#print axioms GrothendieckRing.universalGradingOfEquivalence
#print axioms GrothendieckRing.universalGradingOfEquivalence_degree
#print axioms GrothendieckRing.universalGradingMap
#print axioms GrothendieckRing.universalGradingMap_surjective
#print axioms SimpleClass.subquotientImage_rep_iff
#print axioms IsDominant.surjective_simpleMap
#print axioms PreservesFusionRules.of_tensor_equivalence
#print axioms PreservesFusionRules.gradingCongr
#print axioms PreservesFusionRules.universalGradingEquiv
#print axioms PreservesFusionRules.universalGradingEquiv_degree
#print axioms FusionTable.Relabels.universalGrading
