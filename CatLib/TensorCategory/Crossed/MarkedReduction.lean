/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:22:33 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.Fiber

/-! # A twisted-local representative for each marked category

We record the two equations specifying the grading and the crossings.
The braided descent functor respects the marking up to a monoidal natural
isomorphism, so the resulting crossed class maps back to the given class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging.Marked

open CategoryTheory MonoidalCategory BraidedCategory RightModules FiniteGroupRepresentations
open GaloisAlgebra Deequivariantization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] Abelian.hasFiniteBiproducts

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    (Y : Marked.{v,w} k G)

/-- The crossed class is represented by a twisted-local presentation. -/
def IsReduction (x : CrossedClasses.{v,w} k G) : Prop :=
  ∃ R : Y.Reduction, x = Quot.mk _ R.crossed

variable [NeZero (Fintype.card G : k)]

namespace Reduction
variable {Y} (R : Y.Reduction)

local notation "A" => Y.functions
local notation "ρ" => Y.translations
local notation "Q" => comparison A ρ

/-- Comparison by free modules, with the marking specified on columns. -/
def regauge : Y ⟶ R.crossed.gauged := by
  let := R.crossing.gauging
  let := comparisonMonoidal A ρ
  let h := Deequivariantization.exists_gaugedRepIso Y.inclusion R.crossing
  let : (Q).Braided := {
    toMonoidal := comparisonMonoidal A ρ
    braided := comparison_braided_of_quotient k A (functionAlgebra_connectedEtale Y.inclusion)
      ρ R.crossing R.quotient }
  let : (Q).IsEquivalence := (Deequivariantization.recovery Y.inclusion).isEquivalence_functor
  let : (Q).Linear k := ⟨fun f r => EquivariantObject.Hom.ext
    (Monad.Algebra.Hom.ext (MonoidalLinear.smul_whiskerRight r f (A).X))⟩
  have : h.choose.hom.IsMonoidal := h.choose_spec.1
  exact {
    toFunctor := Q
    braided := inferInstanceAs (Q).Braided
    additive := Functor.additive_of_preserves_binary_products Q
    linear := inferInstanceAs (Functor.Linear k Q)
    square := h.choose.symm
    monoidal := inferInstanceAs h.choose.inv.IsMonoidal }

instance regauge_isEquivalence : R.regauge.toFunctor.IsEquivalence :=
  (Deequivariantization.recovery Y.inclusion).isEquivalence_functor

@[reassoc] theorem regauge_column (V : FDRep k G) (v : V) :
    FiniteCopower.ι k V (𝟙_ Y.Fiber) v ≫ (R.regauge.square.hom.app V).hom =
      moduleColumn Y.inclusion V v :=
  (Deequivariantization.exists_gaugedRepIso Y.inclusion R.crossing).choose_spec.2 V v

end Reduction

/-- The inverse of gauging exists on marked representatives. -/
theorem exists_reduction :
    ∃ x : CrossedClasses.{v,w} k G, Y.IsReduction x ∧ equivariantize x = Quot.mk _ Y :=
  ⟨Quot.mk _ Y.reduction.crossed, ⟨Y.reduction, rfl⟩, Eq.symm (Quot.sound
    (r := Marked.Equivalent) (equivalent_iff.mpr ⟨Y.reduction.regauge, inferInstance⟩))⟩

end CatLib.Gauging.Marked
