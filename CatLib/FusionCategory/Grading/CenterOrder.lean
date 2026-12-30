/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:44:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RepresentationCentralizer
public import CatLib.FusionCategory.Grading.UniversalCharacter
public import CatLib.FusionCategory.Center.Subcategory
public import CatLib.TensorCategory.Deequivariantization.Fusion
public import CatLib.FusionRing.Grading.Coarsening
public import Mathlib.Algebra.Group.Shrink

/-! # Faithful gradings of categories with semisimple center

The central representation functor of a faithful grading is fully
faithful. Consequently the grading group has order invertible in the
ground field. This argument works in characteristic two as well, with
no pivotal structure and no restriction on the universe of the group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionOfCenter Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [IsFusionCategory k (Center C)]

section
variable [Fintype (SimpleClass C)] {G : Type*} [Group G]

/-- A faithful grading of a category whose center is fusion has order
prime to the characteristic. -/
theorem FusionGrading.card_ne_zero_of_fusion_center
    (γ : FusionGrading k C G) (hf : γ.IsFaithful) : (Nat.card G : k) ≠ 0 := by
  let : Finite G := Finite.of_surjective γ.degree hf
  let H := Shrink.{u} G
  let e : H ≃* G := Shrink.mulEquiv
  let : Finite H := Finite.of_equiv G e.symm.toEquiv
  let := Fintype.ofFinite H
  let δ : FusionGrading k C H := γ.coarsen e.symm.toMonoidHom
  have faith : δ.IsFaithful := e.symm.surjective.comp hf
  let := (δ.representationFullyFaithful faith).full
  let := (δ.representationFullyFaithful faith).faithful
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  exact Deequivariantization.card_ne_zero_of_fullyFaithful δ.representationFunctor

end

variable (k C)

/-- The same conclusion for the presentation by simple classes,
independently of a choice of enumeration. -/
theorem semisimpleUniversalGradingGroup_card_ne_zero :
    (Nat.card (semisimpleUniversalGradingGroup k C) : k) ≠ 0 := by
  let := SimpleClass.fintype k C
  rw [← Nat.card_congr (fusionSemisimpleGradingEquiv k C).toEquiv]
  exact (fusionUniversalGrading k C).card_ne_zero_of_fusion_center
    (fusionUniversalGrading_faithful k C)

end CatLib
