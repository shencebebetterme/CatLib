/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:12:21 +08:00
-/
import CatLib.FusionCategory.Grading.Bimodule

open CatLib CategoryTheory MonoidalCategory
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k C G : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] [Group G] (γ : FusionGrading k C G)
    {A : Mon C} [Nonempty (SimpleClass (RightModules A.X))]
    (sep : IsSeparableAlgebraObject A.X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X))
    (neutral : γ.component k C 1 A.X)

local notation "D" => Bimod A A

include neutral in
example (faithful : γ.IsFaithful) :
    letI := bimoduleFusion k A sep irr
    letI := (bimoduleFusion k A sep irr).rigid
    letI := (bimoduleFusion k A sep irr).monoidalPreadditive
    letI := SimpleClass.fintype k D
    ∃ δ : FusionGrading k D G, δ.IsFaithful ∧
      ∀ M, δ.component k D 1 M ↔ γ.component k C 1 M.X := by
  obtain ⟨δ, surj, comp⟩ := γ.exists_faithful_bimodule_grading sep irr neutral faithful
  exact ⟨δ, surj, comp 1⟩

#print axioms FusionGrading.bimodDegreeProjector_idempotent
#print axioms FusionGrading.existsUnique_component_of_simple_bimod
#print axioms FusionGrading.tensorBimod_support
#print axioms FusionGrading.exists_bimodule_in_degree
#print axioms FusionGrading.exists_bimodule_grading
#print axioms FusionGrading.exists_faithful_bimodule_grading
