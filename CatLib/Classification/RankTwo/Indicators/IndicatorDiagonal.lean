/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.Indicators.Indicator

/-! # The remaining diagonal block of the inverse twist trace in rank two -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankTwo
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Only the block on (X ⊗ X) ⊗ X* remains after evaluating the unit
summand of the induction end of the nontrivial simple. -/
theorem induction_inverseTrace_nonunit_block [RigidCategory (Center C)]
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (P : Presentation k C) :
    let Z := centralInductionObj k P.x.rep
    let W := fun i : SimpleClass C => (i.rep ⊗ P.x.rep) ⊗ i.repᘁ
    (r.trace (r.θ.inv.app Z)).asHom.f =
      (leftQuantumTrace (biproduct.ι W P.x ≫ centerDrinfeld Z ≫ (doubleDual C).map (biproduct.π W P.x))).asHom := by
  classical
  intro Z W
  have labels : (Finset.univ : Finset (SimpleClass C)) = {fusionUnitClass k, P.x} := by
    ext i
    simp [P.labels i]
  have hr : Fintype.card (SimpleClass C) = 2 := by
    rw [← Finset.card_univ, labels, Finset.card_pair P.ne_unit.symm]
  have h := induction_inverseTrace_complement k p r ht hr P.x P.ne_unit
  dsimp only at h
  rw [endCounit_section_projection k] at h
  have tot := biproduct.total (f := W)
  rw [labels, Finset.sum_pair P.ne_unit.symm] at tot
  have hc : 𝟙 _ - biproduct.π W (fusionUnitClass k) ≫ biproduct.ι W (fusionUnitClass k) =
      biproduct.π W P.x ≫ biproduct.ι W P.x := by rw [← tot]; abel
  erw [hc, Category.assoc, leftQuantumTrace_cyclic, Category.assoc] at h
  exact h

end CatLib.RankTwo
