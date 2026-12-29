/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:59:49 +08:00
-/
module

public import CatLib.Models.Ising.BasedData
public import CatLib.Models.Ising.Grothendieck
public import CatLib.Models.Ising.RibbonChoices
public import CatLib.Models.SlTwo.IsingGenerator
public import CatLib.Models.SlTwo.Catalog

/-! # The two Ising tensor categories in the catalogue

The Ising lines and the level-two SU(2) lines have the same based ring.
Their positive spin twists are `ζ` and `ζ³`, which give opposite tensor
signs. Both ribbon signs on either category are identified by equivalences
preserving the braiding and the twist on every object.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionCenter RibbonStructure TensorCategory
open SlTwo (SU2)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- Marking by the vacuum, spin and fermion in that order. -/
def nativeMarking : Marking Category :=
  (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .ising) Category
    RankThree.isingNumbering RankThree.ising_categoryTable).identification

/-- At level two every recoupling uses the weight basis `0,1,2`. -/
def Marking.ofLevelTwo (D : SlTwo.RecouplingData 2) : Marking D.Category :=
  (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .ising) D.Category D.labels
    (D.categoryTable_eq.trans SlTwo.ising_table.symm)).identification

/-- The standard quantum Racah model in this basis. -/
def levelTwoMarking : Marking (SU2 2) := Marking.ofLevelTwo (SlTwo.SU2.data 2)

theorem nativeMarking_indices : nativeMarking.indices = RankThree.isingNumbering := rfl

theorem levelTwoMarking_indices : levelTwoMarking.indices = (SlTwo.SU2.data 2).labels := rfl

theorem signedRibbon_false : signedRibbon false = ribbon :=
  ext_twist (congrArg FusionChannels.degreeTwist
    (show signedTwist false = twist from funext fun i => one_mul (twist i)))

theorem native_positive : PositiveRibbon ribbon := by
  rw [← signedRibbon_false]
  exact (spinData false).positive (by simp [spinSign])

theorem native_charge : nativeMarking.charge = chargeAt 0 := by
  let := SimpleClass.fintype ℂ Category
  apply Subtype.ext
  rw [← nativeMarking.positive_charge native_positive, ← signedRibbon_false, signedCharge,
    chargeAt, indexed_val]
  simp [signedTwist, spinSign, twist_spin]

theorem levelTwo_charge : levelTwoMarking.charge = chargeAt 1 := by
  let := SimpleClass.fintype ℂ (SU2 2)
  apply Subtype.ext
  rw [← levelTwoMarking.positive_charge (SlTwo.SU2.standard_positive 2),
    SlTwo.SU2.charge_two, chargeAt, indexed_val]
  norm_num

theorem native_sign : nativeMarking.sign = 1 := by
  rw [nativeMarking.sign_eq_charge_sign, native_charge, chargeAt_sign]
  rfl

theorem levelTwo_sign : levelTwoMarking.sign = -1 := by
  rw [levelTwoMarking.sign_eq_charge_sign, levelTwo_charge, chargeAt_sign]
  rfl

/-- The book's Ising category is the positive TY normalization as a
linear tensor category, compatibly with the based ring identification. -/
theorem native_tambaraYamagami : nativeMarking.BasedEquivalent (tensorMarking 1) := by
  rw [nativeMarking.based_iff_sign, sign_tensorMarking, native_sign]

/-- The level-two category is the negative TY normalization. -/
theorem levelTwo_tambaraYamagami : levelTwoMarking.BasedEquivalent (tensorMarking (-1)) := by
  rw [levelTwoMarking.based_iff_sign, sign_tensorMarking, levelTwo_sign]

/-- The common fusion ring does not give a linear tensor equivalence,
even when neither the labels nor the braiding have to be preserved. -/
theorem not_tensorEquivalent_levelTwo : ¬ IsTensorEquivalent ℂ Category (SU2 2) := by
  rw [← nativeMarking.based_iff levelTwoMarking, nativeMarking.based_iff_sign,
    native_sign, levelTwo_sign]
  decide

/-- Exactly one of the native lines and the standard quantum Racah model
realizes the tensor class of any Ising category. -/
theorem Marking.concrete_dichotomy {C : Type*} [Category* C] [FusionCategory ℂ C]
    (Q : Marking C) :
    Xor (IsTensorEquivalent ℂ C Category) (IsTensorEquivalent ℂ C (SU2 2)) := by
  rw [Xor, ← Q.based_iff nativeMarking, ← Q.based_iff levelTwoMarking,
    Q.based_iff_sign, Q.based_iff_sign, native_sign, levelTwo_sign]
  rcases Int.units_eq_one_or Q.sign with h | h <;> rw [h] <;> decide

/-- The degreewise signed twists are exactly the two twists recovered
by classifying the braiding on the book's category. -/
theorem native_ribbons (b : Bool) : nativeMarking.ribbons b = signedRibbon b := by
  apply nativeMarking.twist_spin_injective
  dsimp only
  rw [nativeMarking.ribbons_twist, native_charge]
  change (spinSign b 2 : ℂ) * (chargeAt 0 : ℂ) = twistScalar ℂ (signedRibbon b)
    ((GradedVec.simpleClassEquiv ℂ : Label ≃ SimpleClass Category) 2)
  rw [signedTwist_scalar, signedTwist, Units.val_mul, twist_spin, chargeAt, indexed_val]
  simp

theorem levelTwo_positive_ribbon :
    levelTwoMarking.ribbons false = RibbonCategory.ribbon (C := SU2 2) :=
  ext_twist (levelTwoMarking.positive.unique_twist (SlTwo.SU2.standard_positive 2))

/-- The two native signed twists are the two choices at index `1 mod 16`. -/
theorem native_ribbon_equivalent (b : Bool) :
    EquivalentOver ℂ (signedRibbon b) ((chargeAt 0).numbering.ribbons b) := by
  rw [← native_ribbons, nativeMarking.ribbon_equivalent_iff]
  exact ⟨native_charge,rfl⟩

/-- The two choices at index `3 mod 16` on the level-two category. -/
theorem levelTwo_ribbon_equivalent (b : Bool) :
    EquivalentOver ℂ (levelTwoMarking.ribbons b) ((chargeAt 1).numbering.ribbons b) :=
  (levelTwoMarking.ribbon_equivalent_iff _ _ _).mpr ⟨levelTwo_charge,rfl⟩

/-- The usual positive quantum-group ribbon at level two. -/
theorem levelTwo_ribbon :
    EquivalentOver ℂ (RibbonCategory.ribbon (C := SU2 2)) (chargeAt 1).ribbon := by
  simpa only [levelTwo_positive_ribbon, ModularHeight.IsingNumbering.ribbons_false]
    using levelTwo_ribbon_equivalent false

end CatLib.Ising
