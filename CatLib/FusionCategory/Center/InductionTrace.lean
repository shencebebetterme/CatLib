/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Induction
public import CatLib.TensorCategory.Pivotal.PivotalTensor

/-! # The Drinfeld trace of central induction -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Close the Drinfeld map between two underlying morphisms by moving the
dual of the outgoing morphism across the half-braiding. -/
theorem centerDrinfeld_block (Z : Center C) {A : C} (i : A ⟶ Z.1) (π : Z.1 ⟶ A) :
    (leftQuantumTrace (i ≫ centerDrinfeld Z ≫ (doubleDual C).map π)).asHom =
      η_ A (Aᘁ) ≫ i ▷ (Aᘁ : C) ≫ (Z.2.β (Aᘁ)).hom ≫ (Aᘁ : C) ◁ π ≫ ε_ A (Aᘁ) := by
  change η_ A (Aᘁ) ≫ (i ≫ centerDrinfeld Z ≫ (πᘁ)ᘁ) ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ) = _
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc (centerDrinfeld Z) (πᘁ), centerDrinfeld_evaluation,
    Z.2.naturality_assoc, rightAdjointMate_comp_evaluation]

/-- The inverse twist under the pivotal trace is exactly the underlying
Drinfeld map. This identifies the inverse moment with a closed half-braiding. -/
theorem forget_inverseTwist_trace [RigidCategory (Center C)] (p : PivotalStructure C)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (Z : Center C) :
    (r.trace (r.θ.inv.app Z)).asHom.f = (leftQuantumTrace (centerDrinfeld Z)).asHom := by
  rw [forget_center_ribbonTrace p r ht]
  change (leftQuantumTrace ((r.θ.inv.app Z).f ≫ p.iso.hom.app Z.1)).asHom = _
  erw [← ht Z, ← Category.assoc,
    ← Center.comp_f, Iso.inv_hom_id_app, Center.id_f, Category.id_comp]

section Induction
variable (k : Type*) [Field k] [IsAlgClosed k]
  {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [RigidCategory D] [MonoidalPreadditive D] [IsMultifusionCategory k D] [Fintype (SimpleClass D)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The induced inverse-twist trace with its input and output cut at a map
to the inducing object is an evaluation of the universal family. -/
theorem endCounit_trace_block (V : D) (i : V ⟶ inductionEnd V) :
    (leftQuantumTrace (i ≫ centerDrinfeld (centralInductionObj k V) ≫
        (doubleDual D).map (endCounit k V))).asHom =
      η_ V (Vᘁ) ≫ (inductionEndEquiv k V V i).app (Vᘁ) ≫ ε_ V (Vᘁ) := by
  have hb := crossing_endCounit k (centralInductionObj k V).2 (endCrossing_evaluation k V) (Vᘁ)
  exact (centerDrinfeld_block (centralInductionObj k V) i (endCounit k V)).trans (by
    rw [inductionEndEquiv_app, ← hb]
    simp only [Category.assoc])

/-- Summing the diagonal components reproduces the trace of the Drinfeld
map on the induction end. Each component uses the actual biproduct maps. -/
theorem induction_drinfeld_trace_sum (V : D) :
    let W := fun i : SimpleClass D => (i.rep ⊗ V) ⊗ i.repᘁ
    leftQuantumTrace (centerDrinfeld (centralInductionObj k V)) = ∑ i : SimpleClass D,
      leftQuantumTrace (biproduct.ι W i ≫ centerDrinfeld (centralInductionObj k V) ≫
        (doubleDual D).map (biproduct.π W i)) := by
  intro W
  let d := centerDrinfeld (centralInductionObj k V)
  have total : (∑ i, biproduct.π W i ≫ biproduct.ι W i) ≫ d = d := by rw [biproduct.total, Category.id_comp]
  have tsum (f : SimpleClass D → (inductionEnd V ⟶ (doubleDual D).obj (inductionEnd V))) :
      leftQuantumTrace (∑ i, f i) = ∑ i, leftQuantumTrace (f i) := by
    apply End.ext
    simp [leftQuantumTrace, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  change leftQuantumTrace d = _
  rw [← total, Preadditive.sum_comp, tsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc]

end Induction

end CatLib.FusionCenter
