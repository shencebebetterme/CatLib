/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:26:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralFactors

/-! # The exchange of factors is a map in the neutral Drinfeld center -/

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

set_option backward.isDefEq.respectTransparency false

local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)

theorem forget_line_eq {g h : G} (e : g = h) :
    (U).mapIso (eqToIso (congrArg (P.relativeLine r) e)) =
      eqToIso (congrArg P.X e) := by subst h; rfl

variable [IsMulCommutative G]

def swapLine (g h : G) :
    P.relativeFactor r h g ⊗ P.relativeLine r (g*h) ≅
      P.relativeLine r h ⊗ P.relativeLine r g :=
  whiskerLeftIso _ (eqToIso (congrArg (P.relativeLine r) (mul_comm' g h))) ≪≫
    P.relativeFactorIso r h g

theorem forget_swapLine (g h : G) :
    (U).mapIso (P.swapLine r g h) =
      whiskerLeftIso (P.factor h g).obj (eqToIso (congrArg P.X (mul_comm' g h))) ≪≫
        P.factorIso h g := by
  apply Iso.ext
  have e := congrArg Iso.hom (P.forget_line_eq r (mul_comm' g h))
  have f := congrArg Iso.hom (P.forget_relativeFactorIso r h g)
  exact congrArg₂ (fun a b => (P.factor h g).obj ◁ a ≫ b) e f

variable (b : BraidedCategory C)

def relativeSwap (g h : G) : P.relativeFactor r g h ⊗ P.relativeLine r (g*h) ≅
    P.relativeFactor r h g ⊗ P.relativeLine r (g*h) :=
  P.relativeFactorIso r g h ≪≫
    RelativeCenter.exchange (P.relativeLine r g) (P.relativeLine r h) (P.inv g) (P.inv h) ≪≫
    (P.swapLine r g h).symm

/-- The neutral factor exchange t(g,h) of Definition 5.3, as an
isomorphism in the center lifting the homogeneous crossing. -/
def centralExchange (g h : G) : P.centralFactor r g h ≅ P.centralFactor r h g :=
  RelativeCenter.supportedIso (P.factor g h).property (P.factor h g).property
    (P.cancelRelative r (g*h) (P.relativeSwap r b g h))

theorem centralExchange_spec (g h : G) :
    (Center.forget (D)).mapIso (P.centralExchange r b g h) =
      (P.decode r b).exchange g h := by
  apply (P.translateIso (g*h) _ _).injective
  let B := @BraidedCategory.braiding _ _ _ (γ.homogeneousBraiding b)
    (P.factors.second g) (P.factors.second h)
  let W := whiskerLeftIso (P.factor h g).obj (eqToIso (congrArg P.X (mul_comm' g h))) ≪≫
    P.factorIso h g
  change _ = (P.translateIso (g*h) _ _) ((P.translateIso (g*h) _ _).symm
    (((P.factorIso g h).isoCongr W).symm ((J).mapIso B)))
  rw [Equiv.apply_symm_apply]
  apply Iso.ext
  change (P.cancelRelative r (g*h) (P.relativeSwap r b g h)).hom.f ▷ P.X (g*h) =
    (P.factorIso g h).hom ≫ ((J).mapIso B).hom ≫ W.inv
  have E : (J).mapIso B = β_ (P.X g) (P.X h) := γ.homogeneousBraiding_apply b _ _
  rw [P.cancelRelative_hom,E,← P.forget_relativeFactorIso r g h,
    show W = _ from (P.forget_swapLine r g h).symm]
  rfl

end Frame

end CatLib.FusionGrading
