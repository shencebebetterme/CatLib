/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:11:28 +08:00
-/
module

public import CatLib.Modular.UnmarkedData
public import CatLib.Models.GradedVec.Twist.PointedRibbon
public import CatLib.GroupTheory.PreMetricGroup
import CatLib.GroupTheory.AbelianTraceSurjective

/-! # Why the vacuum must be marked

An isotropic element of order two acts on the labels by translation.
Changing the dimension signs by its monodromy character and translating
the labels preserves the joint S and T entries. This permutation moves
the vacuum. No ribbon equivalence can induce it or any other matching,
since the translated ribbon is nonpositive.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm
open CategoryTheory MonoidalCategory FusionCenter AbelianThreeCocycle AbelianThreeCocycle.RibbonModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {G : Type} [CommGroup G] [Fintype G] (Q : PreMetricForm ℂ G)
    (x : G) (hx : x ^ 2 = 1) (iso : Q.q x = 1)

include hx iso in
/-- The same pointed braided fusion category has two modular ribbons
with identical unmarked S and T but distinct ribbon equivalence classes. -/
theorem vacuum_shift (hm : Q.IsMetric) (ne : x ≠ 1) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : BraidedFusionCategory ℂ C)
        (r s : RibbonStructure C), Nat.card (SimpleClass C) = Nat.card G ∧
      r.IsModular ℂ ∧ s.IsModular ℂ ∧ PositiveRibbon r ∧ ¬ PositiveRibbon s ∧
      TensorCategory.HaveSameModularData ℂ r.θ s.θ ∧
        ¬ TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ := by
  obtain ⟨v,hv⟩ := exists_cocycle Q.toQuadraticForm
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  let r := ribbon v
  let p := labels v
  change ∀ g, v.val.2 g g = Q.q g at hv
  have hq : (Laws.preMetricForm v.property).q = Q.q := funext hv
  have hr : r.IsModular ℂ := isModular v (by simpa only [IsMetric,hq] using hm)
  have pos : PositiveRibbon r := by
    apply (positiveRibbon_iff r).mpr
    intro i
    refine ⟨1,zero_lt_one,?_⟩
    change ribbonSimpleDimensionOver ℂ r i = _
    rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver,Complex.ofReal_one]
    exact dimension v _
  have ht : twistScalar ℂ r (p x) = 1 := by
    rw [twistScalar_of_iso r (p x) (SimpleClass.repOfIso (line v x)) (twist_line v x),
      hv,iso,Units.val_one]
  let d : (p x).rep ≅ line v x := SimpleClass.repOfIso (line v x)
  let z : line v 1 ≅ 𝟙_ (RibbonModel v) := TwistedGradedVec.lineUnitIso _ v.property.pentagon
  have sq : Nonempty ((p x).rep ⊗ (p x).rep ≅ 𝟙_ (RibbonModel v)) :=
    ⟨(d ⊗ᵢ d) ≪≫ tensorLines v x x ≪≫
      eqToIso (congrArg (line v) ((pow_two x).symm.trans hx)) ≪≫ z⟩
  have hu : p 1 = fusionUnitClass ℂ :=
    (SimpleClass.eq_fusionUnitClass_iff ℂ).mpr ⟨SimpleClass.repOfIso (line v 1) ≪≫ z⟩
  obtain ⟨hs,ns,a,b⟩ := RibbonStructure.translate_obstruction hr pos (p x) sq ht
    (fun h => ne (p.injective (h.trans hu.symm)))
  exact ⟨RibbonModel v,inferInstance,inferInstance,r,r.translate (p x) sq,
    (Nat.card_congr p).symm,hr,hs,pos,ns,a,b⟩

end CatLib.PreMetricForm
