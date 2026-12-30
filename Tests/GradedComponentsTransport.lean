/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:25:35 +08:00
-/
module

import CatLib.FusionCategory.Grading.ComponentTransport
import CatLib.FusionCategory.Grading.FiberParts

/-! # Components over distinct algebraically closed fields -/

open CategoryTheory CatLib
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k l G : Type*} [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l] [Group G]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [Fintype (SimpleClass C)] [FusionCategory l D] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G) (δ : FusionGrading l D G)

-- For an ordinary additive strong monoidal functor, a pointwise
-- comparison of real numbers suffices to transport the actual projections.
example (F : C ⥤ D) [F.Monoidal] [F.Additive]
    (h : ∀ g X, fusionFPDim l (δ.homogeneousPart g (F.obj X)).obj =
      fusionFPDim k (γ.homogeneousPart g X).obj) (g : G) (X : C) :
    (δ.degreeProjector g).app (F.obj X) = F.map ((γ.degreeProjector g).app X) :=
  (δ.degreeProjector_map_iff γ F).mpr ((δ.graded_iff_homogeneousPart_fpDim γ F).mpr h) g X

-- An equivalence admits exactly one transport preserving the profiles.
example (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] :
    ∃! b : FusionGrading l D G, ∀ g X, fusionFPDim l (b.homogeneousPart g (F.obj X)).obj =
      fusionFPDim k (γ.homogeneousPart g X).obj :=
  ⟨γ.transport l F,γ.transport_fpDim l F,fun b h => ((γ.transport_eq_iff_fpDim b F).mpr h).symm⟩

variable (e : C ≌ D) (same : ∀ i, δ.degree (SimpleClass.equivOfEquivalence e i) = γ.degree i)

-- No linearity, tensor comparison or grade group finiteness is needed here.
example (g : G) : (γ.componentCongr δ e same g).functor.Additive := inferInstance

example [e.functor.Monoidal] : (γ.componentCongrIso δ e same 1).hom.IsMonoidal :=
  inferInstance

example [BraidedCategory C] [BraidedCategory D] [e.functor.Braided] :
    (γ.componentCongr δ e same 1).functor.Braided := inferInstance

-- No grading has to be chosen at the target of a tensor equivalence.
example [e.functor.Monoidal] (g : G) :
    γ.Component g ≌ (γ.transport l e.functor).Component g :=
  γ.componentCongr _ e (γ.transport_degree l e.functor) g

#print axioms PreservesFusionRules.fusionGradings
#print axioms PreservesFusionRules.fusionGradings_eq_iff
#print axioms PreservesFusionRules.fusionGradings_faithful_iff
#print axioms PreservesFusionRules.fusionGradings_coarsen
#print axioms FusionGrading.graded_iff_degrees
#print axioms FusionGrading.graded_iff_homogeneousPart_fpDim
#print axioms FusionGrading.componentCongr
#print axioms FusionGrading.componentCongr_additive
#print axioms FusionGrading.componentCongr_linear
#print axioms FusionGrading.componentCongr_monoidal
#print axioms FusionGrading.componentCongr_braided
#print axioms FusionGrading.componentCongrIso_monoidal
#print axioms FusionGrading.transport_eq_iff_projectors
#print axioms FusionGrading.transport_eq_iff_fpDim
#print axioms FusionGrading.transport_fpDim
#print axioms FusionGrading.transport_comp
#print axioms FusionGrading.transport_iso
#print axioms FusionGrading.transport_id
#print axioms FusionGrading.degreeProjector_map_iff
#print axioms FusionGrading.component_iff_of_adjunction
#print axioms FusionGrading.homogeneousPartIso
#print axioms FusionGrading.homogeneousPart_fpDim_map
#print axioms FusionGrading.homogeneousPart_fpDim_image
#print axioms FusionGrading.adjointFiberPartIso
