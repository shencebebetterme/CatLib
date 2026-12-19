/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:32:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralTrees

/-! # The central reassociation of three factors -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

variable (r : P.Central)

open FactorTrees
local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)
variable {g h l m n a : G}
set_option backward.isDefEq.respectTransparency false

variable (p : g*h = m) (q : h*l = n) (e : m*l = a) (f : g*n = a)

def relativeReassociation :
    (P.relativeFactor r h l ⊗ P.relativeFactor r g n) ⊗ P.relativeLine r a ≅
    (P.relativeFactor r g h ⊗ P.relativeFactor r m l) ⊗ P.relativeLine r a :=
  P.relativeRight r q f ≪≫ (α_ _ _ _).symm ≪≫ (P.relativeLeft r p e).symm

/-- The modification ω is a morphism in the neutral Drinfeld center.
The four product witnesses let all branches of a hexagon end at one label. -/
def centralOmega :
    P.centralFactor r h l ⊗ P.centralFactor r g n ≅
      P.centralFactor r g h ⊗ P.centralFactor r m l :=
  RelativeCenter.supportedIso ((P.factor h l ⊗ P.factor g n : D).property)
    ((P.factor g h ⊗ P.factor m l : D).property)
    (P.cancelRelative r a (P.relativeReassociation r p q e f))

theorem centralOmega_spec :
    (P.rightTree r q f).hom ≫ (α_ (P.X g) (P.X h) (P.X l)).inv =
      (P.centralOmega r p q e f).hom.f.hom ▷ P.X a ≫ (P.leftTree p e).hom := by
  change _ = (P.cancelRelative r a (P.relativeReassociation r p q e f)).hom.f ▷ P.X a ≫ _
  rw [P.cancelRelative_hom,← P.forget_right r q f,← P.forget_left r p e]
  apply (cancel_mono ((U).mapIso (P.relativeLeft r p e)).inv).mp
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rfl

theorem centralOmega_inv :
    (P.leftTree p e).hom ≫ (α_ (P.X g) (P.X h) (P.X l)).hom =
      (P.centralOmega r p q e f).inv.f.hom ▷ P.X a ≫ (P.rightTree r q f).hom := by
  let w := (I).mapIso ((Center.forget (D)).mapIso (P.centralOmega r p q e f))
  apply (cancel_epi (w.hom ▷ P.X a)).mp
  change _ = w.hom ▷ P.X a ≫ w.inv ▷ P.X a ≫ _
  rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,Category.id_comp,← Category.assoc]
  change ((P.centralOmega r p q e f).hom.f.hom ▷ P.X a ≫ _) ≫ _ = _
  rw [← P.centralOmega_spec,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Frame

end CatLib.FusionGrading
