/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.TensorCategory.Pivotal.PivotalDimension
public import CatLib.FusionCategory.Center.TraceDimension
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.FusionCategory.Center.Trace
public import CatLib.Classification.RankTwo.Pivotal.Spherical
public import CatLib.Classification.RankTwo.Center.InductionGram

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (quantumDimension pivotalDimension pivotalDimension_biproduct quantumDimension_natural_sum
   pivotalDimension_sum_simples)

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Rank-two coordinates of the pivotal dimension. -/
theorem Presentation.pivotalDimension_eq (P : Presentation k C) (p : PivotalStructure C)
    (hu : pivotalDimension k p (𝟙_ C) = 1) (X : C) :
    pivotalDimension k p X =
      (Module.finrank k ((fusionUnitClass k).rep ⟶ X) : k) +
      (Module.finrank k (P.x.rep ⟶ X) : k) * pivotalDimension k p P.x.rep := by
  classical
  have labels : (Finset.univ : Finset (SimpleClass C)) = {fusionUnitClass k, P.x} := by
    ext i
    simp [P.labels i]
  have hunit : pivotalDimension k p (fusionUnitClass k).rep = 1 :=
    (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso k))).trans hu
  rw [pivotalDimension_sum_simples, labels, Finset.sum_pair P.ne_unit.symm, hunit, mul_one]

end CatLib.RankTwo
