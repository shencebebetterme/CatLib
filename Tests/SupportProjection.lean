/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:49:04 +08:00
-/
module

import CatLib.FusionCategory.SupportedFunctor
import CatLib.FusionCategory.Grading.LiftDegreeProjectors
import CatLib.FusionCategory.Grading.PulledComponents
import CatLib.FusionCategory.Grading.Bimodule
import CatLib.FusionCategory.RelativeProduct.Projection

/-! # Support projection and transport of gradings -/

open CategoryTheory CatLib
noncomputable section

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (ss : ∀ X : C, IsFiniteSemisimple X) (tt : ∀ Y : D, IsFiniteSemisimple Y)
    (S : Set (SimpleClass C)) (T : Set (SimpleClass D))
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive]

include ss tt in
example (a : F ⊣ G) (l : ∀ X, simpleSupport S X → simpleSupport T (F.obj X))
    (r : ∀ Y, simpleSupport T Y → simpleSupport S (G.obj Y))
    (p : ∀ X, SupportedPart (simpleSupport S) X) (q : ∀ Y, SupportedPart (simpleSupport T) Y) :
    Nonempty (SupportedPart.projection p ⋙ F ≅ F ⋙ SupportedPart.projection q) :=
  ⟨SupportedPart.projectionIso ss tt F
    ((Semisimple.map_supportProjector_iff_of_adjunction ss S tt T F a).mpr ⟨l,r⟩) p q⟩

end

section
variable {k C D G : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G) (F : D ⥤ C) [F.Faithful] [F.Additive] [F.Monoidal]

example (h : ∀ i : SimpleClass D, ∃ g, γ.component k C g (F.obj i.rep)) :
    ∃! δ : FusionGrading k D G, ∀ g X, δ.component k D g X ↔ γ.component k C g (F.obj X) :=
  (γ.liftsDegrees_iff_existsUnique_grading F).mp
    ((γ.liftsDegrees_iff_homogeneous (fun X => IsMultifusionCategory.semisimple (k := k) X) F).mpr h)

example (l : γ.LiftsDegrees F) (g : G) (X : D) :
    F.obj (l.grading.homogeneousPart g X).obj ≅ (γ.homogeneousPart g (F.obj X)).obj :=
  (γ.homogeneousPartIso l.grading F l.rep g).app X

end

#print axioms Adjunction.map_end_iff
#print axioms Semisimple.map_supportProjector_iff
#print axioms Semisimple.map_supportProjector_iff_of_adjunction
#print axioms SupportedPart.leftAdjunction
#print axioms SupportedPart.projectionIso_unique
#print axioms SupportedPart.exists_projectionIso_iff
#print axioms ClosedSimpleClasses.projectionIso
#print axioms ClosedSimpleClasses.projection_tensor_right
#print axioms FusionGrading.degreeProjector_map_iff
#print axioms FusionGrading.component_iff_of_adjunction
#print axioms FusionGrading.bimod_liftsDegrees
#print axioms FusionGrading.existsUnique_component_of_simple_bimod
#print axioms FusionGrading.exists_bimodule_grading
#print axioms FusionGrading.liftsDegrees_iff_homogeneous
#print axioms FusionGrading.liftsDegrees_iff_existsUnique_grading
#print axioms FusionGrading.homogeneousPartIso
#print axioms FusionGrading.homogeneousPart_fpDim_map
