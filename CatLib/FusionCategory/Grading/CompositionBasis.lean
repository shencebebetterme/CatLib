/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:45:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorRelation
public import CatLib.FusionCategory.Grading.Coarsening
public import CatLib.FusionRing.Grading.Relabeling
public import CatLib.TensorCategory.Semisimple.Grading

/-! # The fusion and Grothendieck presentations of a grading

Both positive bases use the same simple classes and detect the same
tensor product constituents. They specify identical degree maps for
arbitrary grading groups.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]

theorem fusion_composition_support (i j l : SimpleClass C) :
    (fusionPositiveBasis (C := C) k).coeff i j l ≠ 0 ↔
      (compositionPositiveBasis (C := C) k).coeff i j l ≠ 0 :=
  (fusion_coeff_ne_zero_iff k i j l).trans
    (composition_coeff_ne_zero_iff k (IsMultifusionCategory.semisimple k) i j l).symm

/-- Identify every grading on the fusion basis with a grading of the
composition basis without changing any simple degree. -/
def fusionSemisimpleGradings (G : Type*) [Group G] :
    FusionGrading k C G ≃ SemisimpleGrading k C G :=
  PositiveBasis.gradingCongr (Equiv.refl _) (fusion_composition_support k C) G

/-- The universal degrees of the composition basis on the finite fusion basis. -/
def compositionGrading : FusionGrading k C (semisimpleUniversalGradingGroup k C) :=
  (fusionSemisimpleGradings k C _).symm (semisimpleUniversalGrading k C)

/-- The two presentations of the universal group impose the same relations. -/
def fusionSemisimpleGradingEquiv :
    fusionUniversalGradingGroup k C ≃* semisimpleUniversalGradingGroup k C :=
  PositiveBasis.universalGradingCongr (Equiv.refl _) (fusion_composition_support k C)

theorem fusionSemisimpleGradingEquiv_degree (i : SimpleClass C) :
    fusionSemisimpleGradingEquiv k C ((fusionUniversalGrading k C).degree i) =
      (semisimpleUniversalGrading k C).degree i :=
  (compositionGrading k C).lift_degree _ i

end CatLib
