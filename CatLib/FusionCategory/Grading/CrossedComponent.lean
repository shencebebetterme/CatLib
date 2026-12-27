/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:26:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardComponent

/-! # Picard modules of a braided crossed extension

A central inclusion of the neutral component gives a positive charge
by restriction to homogeneous objects. In particular the neutral
crossings of a faithful braided crossed extension give Picard modules.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction RelativeCenter
open CategoricalGroupAction
open scoped Classical MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {γ : FusionGrading k C G} (hf : γ.IsFaithful)

namespace FusionGrading
variable {b : ∀ W : γ.Component 1, HalfBraiding W.obj}
    (h : IsCentralInclusion (P := γ.component k C 1) b)

/-- Restriction of a central inclusion to the multiplication system of the grading. -/
def chargeOfCentral (h : IsCentralInclusion (P := γ.component k C 1) b) :
    (γ.picardMultiplication hf).NeutralCharge where
  iso g X m := (γ.component k C g).isoMk ((b X).β m.obj)
  natural g X _ _ f := (γ.component k C g).hom_ext ((b X).naturality f.hom)
  charge g _ _ f m := (γ.component k C g).hom_ext (h.1 f m.obj)
  pair g l X m n := by
    apply (γ.component k C (g*l)).hom_ext
    have a := congrArg (· ≫ (α_ m.obj n.obj X.obj).hom) ((b X).monoidal m.obj n.obj)
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at a
    rw [← tensorHom_id,← id_tensorHom m.obj] at a
    exact a
  tensor g X Y m := by
    apply (γ.component k C g).hom_ext
    have a := congrArg (· ≫ (α_ m.obj X.obj Y.obj).inv) (h.2 X Y m.obj)
    simp only [RelativeHalfBraiding.crossProduct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id] at a
    exact a

theorem chargeOfCentral_positive :
    letI := h.braided
    (chargeOfCentral hf h).Positive := by
  let := h.braided
  intro g X Y m
  apply (γ.component k C g).hom_ext
  change ((b X).β (Y.obj ⊗ m.obj)).hom =
    ((α_ X.obj Y.obj m.obj).inv ≫ ((b X).β Y.obj).hom ▷ m.obj ≫ (α_ Y.obj X.obj m.obj).hom) ≫
      Y.obj ◁ ((b X).β m.obj).hom ≫ (α_ Y.obj m.obj X.obj).inv
  rw [Category.assoc,Category.assoc]
  exact (b X).monoidal Y.obj m.obj
end FusionGrading

namespace CrossedBraiding
variable [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)

/-- The charge induced by the crossed braiding uses the given braiding on the neutral sector. -/
theorem positiveCharge :
    letI := B.neutralBraided
    (FusionGrading.chargeOfCentral hf B.neutral_central).Positive :=
  FusionGrading.chargeOfCentral_positive hf B.neutral_central

/-- The original homogeneous component with its Picard structure over the neutral sector. -/
def picardModule [CharZero k] (hf : γ.IsFaithful) (g : G) :
    letI := B.neutralBraided
    PicardModule k (γ.Component 1) := by
  letI := B.neutralBraided
  exact (B.positiveCharge hf).picard _ g
end CrossedBraiding
end CatLib
