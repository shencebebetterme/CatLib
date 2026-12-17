/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.Center.CenterClassification
public import CatLib.Classification.RankTwo.Center.InductionCenter

/-! # Rank-two classification from the central twist theorems

The actual central induction functor and its underlying object are constructed
from the fusion category. For a compatible ribbon fusion center, the remaining
twist inputs are finite order on central simples and the first-indicator trace
on induction of the nonunit simple.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.RankTwo

open CatLib CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]

/-- The pivot, its compatible ribbon structure on the fusion center, and the two
central twist theorems imply the exhaustiveness part of the rank-two classification. -/
theorem classification_of_central_twists (hr : Fintype.card (SimpleClass C) = 2)
    (p : PivotalStructure C) (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (horder : ∀ b : SimpleClass (Center C), IsOfFinOrder (End.of (r.θ.hom.app b.rep)))
    (hzero : ∀ x : SimpleClass C, x ≠ fusionUnitClass ℂ →
      r.trace (r.θ.hom.app (centralInductionObj ℂ x.rep)) = 0) :
    ∃ (x : SimpleClass C) (n : ℕ) (e : K n ≃+* GrothendieckRing C),
      n ≤ 1 ∧ x ≠ fusionUnitClass ℂ ∧ e QuadraticAlgebra.omega = GrothendieckRing.of x.rep := by
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨P⟩ := nonempty_presentation ℂ C hr
  let I := (inductionAdjunction (C := C) ℂ).1
  let adj : Center.forget C ⊣ I := (inductionAdjunction ℂ).2
  refine ⟨P.x, P.n, P.ringEquiv, ?_, P.ne_unit, P.generator⟩
  exact P.coefficient_le_one_of_center p r ht adj (fun j => inductionComparison_isIso ℂ adj j.rep)
    horder (hzero P.x P.ne_unit)

end CatLib.RankTwo
