/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:14:47 +08:00
-/
module

public import CatLib.Models.Ising.LevelTwo
public import CatLib.Models.SlTwo.LevelTwoCategory
public import CatLib.Models.SlTwo.SignedRibbon

/-! # Comparing the level-two recouplings with either ribbon sign

The Racah construction and the parity modification of Ising lines
give ribbon equivalent categories. The comparison applies to every
level-two recoupling with the specified quantum-group crossing and
extends to the two possible parity choices on the twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionCenter RibbonStructure
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (D E : SlTwo.RecouplingData 2)

private theorem recoupling_dimension :
    ribbonSimpleDimensionOver ℂ D.ribbon ((Marking.ofLevelTwo D).labels 2) =
      SlTwo.complexS 2 0 1 := by
  rw [← sMatrix_vacuum_over, ← (Marking.ofLevelTwo D).indices_unit]
  exact congrFun (congrFun D.sMatrix_eq 0) 1

/-- Completeness of the two spin invariants upgrades the common
vacuum row and Casimir phases to an actual ribbon equivalence. -/
theorem recoupling_ribbon : EquivalentOver ℂ D.ribbon E.ribbon :=
  ((Marking.ofLevelTwo D).ribbon_iff_spin (Marking.ofLevelTwo E) D.ribbon E.ribbon).mpr
    ⟨(recoupling_dimension D).trans (recoupling_dimension E).symm,
      (D.twistScalar_label 1).trans (E.twistScalar_label 1).symm⟩

theorem recoupling_charge : (Marking.ofLevelTwo D).charge = chargeAt 1 := by
  have h := ((Marking.ofLevelTwo D).ribbon_iff_parameter levelTwoMarking _ _).mp
    (recoupling_ribbon D (SlTwo.SU2.data 2))
  exact (congrArg Prod.fst h).trans levelTwo_charge

theorem spinSign_sq (b : Bool) : (spinSign b 2 : ℂ) ^ 2 = 1 := by
  cases b <;> norm_num [spinSign]

/-- On every level-two recoupling the abstract choice of ribbon is the
explicit degreewise twist with the corresponding parity sign. -/
theorem recoupling_ribbons (b : Bool) :
    (Marking.ofLevelTwo D).ribbons b = D.signedRibbon (spinSign b 2 : ℂ) (spinSign_sq b) := by
  apply (Marking.ofLevelTwo D).twist_spin_injective
  dsimp only
  rw [(Marking.ofLevelTwo D).ribbons_twist, recoupling_charge]
  change (spinSign b 2 : ℂ) * (chargeAt 1 : ℂ) =
    twistScalar ℂ (D.signedRibbon _ _) (D.labels 1)
  rw [D.signedTwistScalar, SlTwo.twist_level_two_spin, twist_spin, chargeAt, indexed_val]
  norm_num

theorem recoupling_parameter (b : Bool) :
    (Marking.ofLevelTwo D).ribbonParameter (D.signedRibbon _ (spinSign_sq b)) =
      (chargeAt 1,b) := by
  rw [← recoupling_ribbons, Marking.ribbonParameter, recoupling_charge,
    Equiv.symm_apply_apply]

/-- Exact recognition of the signed recouplings as ribbon categories. -/
theorem recoupling_signed_iff (b c : Bool) :
    EquivalentOver ℂ (D.signedRibbon _ (spinSign_sq b)) (E.signedRibbon _ (spinSign_sq c)) ↔
      b = c := by
  rw [(Marking.ofLevelTwo D).ribbon_iff_parameter (Marking.ofLevelTwo E),
    recoupling_parameter D, recoupling_parameter E, Prod.mk.injEq, and_iff_right rfl]

/-- The parity-cocycle construction agrees with the Racah model. -/
theorem parity_ribbon :
    EquivalentOver ℂ SlTwo.LevelTwo.data.ribbon (RibbonCategory.ribbon (C := SlTwo.SU2 2)) :=
  recoupling_ribbon SlTwo.LevelTwo.data (SlTwo.SU2.data 2)

/-- For each signed recoupling comparison, all three weight labels
are carried to their prescribed counterparts. -/
theorem recoupling_signed_labels (b : Bool) :
    ∃ F : LinearBraidedEquivalence ℂ D.Category E.Category,
      TensorCategory.PreservesTwist F.equiv.functor (D.signedRibbon _ (spinSign_sq b)).θ
        (E.signedRibbon _ (spinSign_sq b)).θ ∧
      ∀ i, SimpleClass.mapEquivalence F.equiv.functor (D.labels i) = E.labels i := by
  obtain ⟨F,h⟩ := (recoupling_signed_iff D E b b).mpr rfl
  exact ⟨F, h, fun i => congrArg (fun f : Fin 3 ≃ SimpleClass E.Category => f i)
    ((Marking.ofLevelTwo D).map_indices (Marking.ofLevelTwo E) F.equiv)⟩

end CatLib.Ising
