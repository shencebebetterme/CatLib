/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.FirstIndicator
public import CatLib.Classification.RankTwo.Indicators.IndicatorCrossing
public import CatLib.Classification.RankTwo.Indicators.IndicatorExclusion

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped MonoidalCategory

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (centerDrinfeld_block_of_pairing reducedClosure induction_diagonal_eq_reducedClosure
   induction_diagonal_zero induction_inverseTrace_zero_of_hom_zero)

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
private theorem hom_from_unit_zero {x : SimpleClass C} (hx : x ≠ fusionUnitClass k)
    (f : 𝟙_ C ⟶ x.rep) : f = 0 := by
  by_contra hn
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have : IsIso f := (isIso_iff_nonzero f).mpr hn
  exact hx (by simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩)

/-- The inverse twist trace of the nonunit induced simple in rank two vanishes. -/
theorem Presentation.induction_inverseTrace_zero [RigidCategory (Center C)]
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (P : Presentation k C) :
    r.trace (r.θ.inv.app (centralInductionObj k P.x.rep)) = 0 :=
  induction_inverseTrace_zero_of_hom_zero k p r ht P.x.rep (hom_from_unit_zero k P.ne_unit)

/-- The classification of a pivotal category with its ribbon center follows
from finite order of central twists. The nonunit trace is evaluated internally. -/
theorem classification_of_central_twist_orders
    {D : Type*} [Category* D] [FusionCategory ℂ D] [Fintype (SimpleClass D)]
    [RigidCategory (Center D)] [IsFusionCategory ℂ (Center D)]
    (hr : Fintype.card (SimpleClass D) = 2)
    (p : PivotalStructure D) (r : RibbonStructure (Center D))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (ho : ∀ b : SimpleClass (Center D), IsOfFinOrder (End.of (r.θ.hom.app b.rep))) :
    ∃ (x : SimpleClass D) (n : ℕ) (e : K n ≃+* GrothendieckRing D),
      n ≤ 1 ∧ x ≠ fusionUnitClass ℂ ∧ e QuadraticAlgebra.omega = GrothendieckRing.of x.rep := by
  apply classification_of_diagonal_crossing hr p r ht ho
  intro x hx
  exact induction_diagonal_zero ℂ x.rep (hom_from_unit_zero ℂ hx) x

end CatLib.RankTwo
