/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:25:41 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeCancellation
public import CatLib.TensorCategory.Center.RelativeInverse
public import CatLib.FusionCategory.Grading.CentralBraiding

/-! # The central factor set of a crossed grading -/

@[expose] public section
noncomputable section
namespace CatLib.LinearGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type u} [Group G] (γ : LinearGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component 1)

variable (r : P.Central)

set_option backward.isDefEq.respectTransparency false

local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)

def relativeLine (g : G) : R := ⟨P.X g,r g⟩

local instance relPair (g : G) : ExactPairing (P.relativeLine r g).1 (P.back g) :=
  P.linePairing g

theorem relativeLine_inv (g : G) : IsTensorInvertible (P.relativeLine r g) :=
  (P.relativeLine r g).invertible_of_pairing (P.back g) (P.inv g)

def relativeBack (g : G) : R :=
  (P.relativeLine r g).inverse (P.back g) (P.inv g)

def relativeEval (g : G) : P.relativeBack r g ⊗ P.relativeLine r g ≅ 𝟙_ (R) :=
  RelativeCenter.isoMk (P.evalLine g)
    (fun T => RelativeHalfBraiding.mate_cap_central (Y := P.back g) ((P.relativeLine r g).2.β T))

def relativeFactor (g h : G) : R :=
  (P.relativeLine r g ⊗ P.relativeLine r h) ⊗ P.relativeBack r (g*h)

/-- Galindo, Remark 5.2. The relative half-braidings of the generators
give a half-braiding of their factor in the neutral component. -/
def centralFactor (g h : G) : Center (D) :=
  RelativeCenter.supported (P.relativeFactor r g h) (P.factor g h).property

theorem centralFactor_obj (g h : G) : (P.centralFactor r g h).1 = P.factor g h := rfl

def relativeFactorIso (g h : G) :
    P.relativeFactor r g h ⊗ P.relativeLine r (g*h) ≅ P.relativeLine r g ⊗ P.relativeLine r h :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (P.relativeEval r (g*h)) ≪≫ ρ_ _

theorem forget_relativeFactorIso (g h : G) :
    (U).mapIso (P.relativeFactorIso r g h) = P.factorIso g h := Iso.ext rfl

def cancelRelative (g : G) {V W : R}
    (e : V ⊗ P.relativeLine r g ≅ W ⊗ P.relativeLine r g) : V ≅ W :=
  let := (P.relativeLine_inv r g).isEquivalence_tensorRight
  (tensorRight (P.relativeLine r g)).preimageIso e

theorem cancelRelative_hom (g : G) {V W : R}
    (e : V ⊗ P.relativeLine r g ≅ W ⊗ P.relativeLine r g) :
    (P.cancelRelative r g e).hom.f ▷ P.X g = e.hom.f := by
  let := (P.relativeLine_inv r g).isEquivalence_tensorRight
  exact congrArg RelativeCenter.Hom.f ((tensorRight (P.relativeLine r g)).map_preimage e.hom)

end Frame

end CatLib.LinearGrading
