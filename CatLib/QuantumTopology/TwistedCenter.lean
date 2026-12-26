/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:31:38 +08:00
-/
module
public import CatLib.TensorCategory.Functor.Equivalence.Laws

public import CatLib.QuantumTopology.VecG
public import CatLib.QuantumTopology.Ribbon
public import CatLib.Models.GradedVec.Twist.DoubleData
public import CatLib.Modular.MignardSchauenburg.OrderFiftyFive

/-! # Transport from the matrix center to the representations of the twisted double

The matrix model and the graded-vector-space model have different choices
of duals. Positivity identifies their twists under the fixed-cocycle
braided equivalence, without identifying those duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology.TwistedCenter
open CategoryTheory FusionCenter TwistedGradedVec TwistedDouble
open groupCohomology CatLib.TensorCategory.VecG
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
  braidedFusionCenter braidedFusionRep
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G : Type} [Group G] [Fintype G] (ω : mulCocycles₃ G ℂˣ)

local notation "Z" w => CatLib.TensorCategory.DrinfeldCenter (CatLib.TensorCategory.VecG ℂ w)

local instance matrixFusion : BraidedFusionCategory ℂ (Z ω) := by
  let : CatLib.AdmitsFusion ℂ (Z ω) := (isModularTensorCategory_centerTwist ω).1.1
  let := AdmitsFusion.withDuals ℂ (Z ω)
  exact BraidedFusionCategory.ofExisting ℂ _

def matrixRibbon : RibbonStructure (Z ω) :=
  ribbon (centerTwist ℂ ω) (isModularTensorCategory_centerTwist ω).1.2

theorem matrixPositive : PositiveRibbon (matrixRibbon ω) :=
  (positive_iff _).mp (isPositiveTwist_centerTwist ω)

theorem matrixModular : (matrixRibbon ω).IsModular ℂ :=
  (modular_iff ℂ _).mp (isModularTensorCategory_centerTwist ω)

def comparison :
    LinearBraidedEquivalence ℂ (Center (TwistedGradedVec ω.val (cocycle ω))) (Z ω) where
  equiv := (gradedCenterEquivalence ω).equiv
  braided := (gradedCenterEquivalence ω).braided
  additive := ⟨fun {_ _ f g} => (gradedCenterEquivalence ω).equiv.functor.map_add (f := f) (g := g)⟩
  linear := ⟨fun f a => (gradedCenterEquivalence ω).equiv.functor.map_smul a f⟩

def data : ModularDataEquiv ℂ (centerRibbon (cocycle ω)) (matrixRibbon ω) :=
  (centerRibbon_positive _).modularDataEquiv (matrixPositive ω) (comparison ω)

variable {ω} {η : mulCocycles₃ G ℂˣ} (n : IsNormalizedAssociator ω.val)
  (m : IsNormalizedAssociator η.val)

theorem rank :
    Nat.card (SimpleClass (Rep (cocycle ω) n)) = CatLib.simpleRank (Z ω) := by
  let F := (centerComparison (cocycle ω) n).symm.trans (comparison ω)
  exact Nat.card_congr (SimpleClass.equivOfEquivalence F.equiv)

include n m in
theorem same (h : CatLib.TensorCategory.HaveSameModularData ℂ (centerTwist ℂ ω) (centerTwist ℂ η)) :
    Nonempty (LabelDataEquiv ω.val η.val) := by
  obtain ⟨e⟩ := sameData (matrixPositive ω) (matrixPositive η) (matrixModular η) h
  exact ⟨LabelDataEquiv.ofCenter (cocycle ω) n (cocycle η) m
    (((data ω).trans e).trans (data η).symm)⟩

theorem inequivalent (h : ¬ CatLib.TensorCategory.IsBraidedEquivalent ℂ (Z ω) (Z η)) :
    ¬ Nonempty (LinearBraidedEquivalence ℂ (Rep (cocycle ω) n) (Rep (cocycle η) m)) := by
  rintro ⟨E⟩
  let F := (comparison ω).symm.trans (centerComparison (cocycle ω) n)
  let H := (comparison η).symm.trans (centerComparison (cocycle η) m)
  exact h ((TensorCategory.isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨(F.trans E).trans H.symm⟩)

end CatLib.QuantumTopology.TwistedCenter
