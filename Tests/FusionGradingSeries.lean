/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:19:43 +08:00
-/
import CatLib.FusionCategory.Grading.Nilpotence

/-! # The universal grading, the upper central series and categorical nilpotence -/

noncomputable section
open CategoryTheory CatLib
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]

example (h : IsPointedTensorCategory (C := C)) : IsNilpotentFusion C :=
  nilpotent_of_pointed k h

example (h : IsSolvableFusion k C) : IsWeaklyGroupTheoreticalFusion k C :=
  weaklyGroupTheoretical_of_solvable k h

variable [Fintype (SimpleClass C)]

example : (fusionUniversalGrading k C).component k C 1 = adjointSubcategory ⊤ :=
  fusionUniversalGrading_neutral k C

example {G : Type*} [Group G] (γ : FusionGrading k C G) :
    ∃! f : fusionUniversalGradingGroup k C →* G,
      ∀ i, f ((fusionUniversalGrading k C).degree i) = γ.degree i :=
  fusionUniversalGrading_lift k C γ

example : IsNilpotentFusion C ↔ (fusionBasedRingData (C := C) k).IsNilpotent :=
  isNilpotentFusion_iff_basedRing k C

#print axioms fusionUniversalGradingGroup_finite
#print axioms fusionUniversalGrading_neutral
#print axioms fusionUniversalGrading_lift
#print axioms FusionGrading.adjoint_le_neutral
#print axioms tensorUpperCentral_support
#print axioms isNilpotentFusion_iff_basedRing
#print axioms nilpotent_of_pointed
#print axioms nilpotent_of_cyclicallyNilpotent
#print axioms weaklyGroupTheoretical_of_groupTheoretical
#print axioms weaklyGroupTheoretical_of_solvable
