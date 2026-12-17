/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:19:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RibbonPairings

/-! # The pivotal structure induced by the two word pairings on a pure pair -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PivotalTransport
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Prod NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (p : PivotalStructure C) {X Y : C}

theorem compatible_reverse (P : Pairings X)
    (h : ∃ g, Compatible (paired p X) P (𝟙 X) g) :
    ∃ g, Compatible (paired (reversePivotal p) (mop X)) (reverse P) (𝟙 _) g := by
  apply (compatible_iff _ _ _).mpr
  have e := reverse_natural _ _ (𝟙 X) ((compatible_iff _ _ _).mp h)
  rw [paired,Pairings.liftIso_ofLift]
  exact e

theorem compatible_product (P : Pairings X) (Q : Pairings Y)
    (a : ∃ g, Compatible (paired p X) P (𝟙 X) g)
    (b : ∃ g, Compatible (paired p Y) Q (𝟙 Y) g) :
    (delignePivotal ℂ T p).iso.hom.app (T.tensor.obj.obj (X,mop Y)) =
      (push T.tensor.obj (pair P (reverse Q))).liftIso.hom := by
  obtain ⟨g,hg⟩ := a
  obtain ⟨u,hu⟩ := compatible_reverse p Q b
  have e := push_natural T.tensor.obj _ _ _ _ (compatible_pair hg hu)
  change T.tensor.obj.map (𝟙 (X,mop Y)) ≫ _ =
    _ ≫ (doubleDual E).map (T.tensor.obj.map (𝟙 (X,mop Y))) at e
  rw [T.tensor.obj.map_id,(doubleDual E).map_id,Category.id_comp,Category.comp_id] at e
  rw [delignePivotal,productPivotal_app]
  exact e.symm

variable [BraidedCategory D] (e : D ≌ Center C) [e.functor.Braided] (hp : p.IsSpherical)
    {A B A' B' : D} (a : ExactPairing A A') (b : ExactPairing B B')
local notation "F" => CentralLift.base e
local notation "r" => RibbonStructure.pullback (ribbonCenterOfSpherical ℂ p hp) e.functor
local notation "G" => CategoryTheory.Functor.prod (F) (reversedFunctor (F))

theorem turn_product :
    (delignePivotal ℂ T p).iso.hom.app (T.tensor.obj.obj ((F).obj A,mop ((F).obj B))) =
      (push T.tensor.obj (push (G) (pair (turn (r) a) (reverse (turn (r) b))))).liftIso.hom :=
  compatible_product T p _ _ (turn_compatible e p hp a) (turn_compatible e p hp b)

end CatLib.Frobenius.PivotalTransport
