/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:32:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralAssociator
public import CatLib.FusionCategory.Grading.CentralMixedHexagon

/-! # Exchanging adjacent generators in the two branch coordinates -/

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

variable [IsMulCommutative G] (b : BraidedCategory C)

theorem pairAt_exchange (p : g*h = m) (p' : h*g = m) :
    (P.pairAt p).hom ≫ (β_ (P.X g) (P.X h)).hom =
      (P.centralExchange r b g h).hom.f.hom ▷ P.X m ≫ (P.pairAt p').hom := by
  subst m
  have l : P.pairAt (rfl : g*h = g*h) = P.factorIso g h := by
    apply Iso.ext
    simp [pairAt]
  have w : P.pairAt p' = (U).mapIso (P.swapLine r g h) := (P.forget_swapLine r g h).symm
  rw [l,w,← P.forget_relativeFactorIso r g h]
  change _ = (P.cancelRelative r (g*h) (P.relativeSwap r b g h)).hom.f ▷ P.X (g*h) ≫ _
  rw [P.cancelRelative_hom]
  apply (cancel_mono ((U).mapIso (P.swapLine r g h)).inv).mp
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rfl

theorem leftTree_swap (p : g*h = m) (p' : h*g = m) (e : m*l = a) :
    (P.leftTree p e).hom ≫ (β_ (P.X g) (P.X h)).hom ▷ P.X l =
      (P.centralExchange r b g h).hom.f.hom ▷ (P.factor m l).obj ▷ P.X a ≫
        (P.leftTree p' e).hom :=
  left_swap _ _ _ _ _ (P.pairAt_exchange r b p p')

theorem rightTree_swap (q : h*l = n) (q' : l*h = n) (f : g*n = a) :
    (P.rightTree r q f).hom ≫ P.X g ◁ (β_ (P.X h) (P.X l)).hom =
      (P.centralExchange r b h l).hom.f.hom ▷ (P.factor g n).obj ▷ P.X a ≫
        (P.rightTree r q' f).hom := by
  apply right_swap _ _ _ _ _ _ _ (P.pairAt_exchange r b q q')
  exact ((r g).naturality_inv (P.centralExchange r b h l).hom.f).symm

end Frame

end CatLib.FusionGrading
