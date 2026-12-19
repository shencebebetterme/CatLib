/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:44:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossingSquareRotate
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTwist
public import CatLib.FusionCategory.Grading.GeneratorHalfBraiding
public import CatLib.FusionCategory.Grading.CentralMixedHexagon

/-! # Mixed hexagons extend the crossings of neutral generators -/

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

open RelativeHalfBraiding CrossingSquare
local notation "H" => γ.Homogeneous
variable (r : P.Central)
local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)
open Category
set_option backward.isDefEq.respectTransparency false

def neutralRelative (c : BraidedCategory (D)) (V : D) : RelativeHalfBraiding (I) V.obj :=
  liftHalf (Center.ofBraidedObj V).2

variable (t : G → TensorIdentityAut (γ.Component 1))

theorem lineCross_twist (g : G) (V : D) :
    (J).mapIso (P.lineCross r g V ((t g).val.asIso.app V)) = ((r g).twist (t g)).β V := by
  let := (P.inv g).isEquivalence_tensorRight
  unfold lineCross
  rw [Equiv.trans_apply]
  refine Eq.trans ((Functor.FullyFaithful.ofFullyFaithful (J)).isoEquiv.apply_symm_apply _) ?_
  apply Iso.ext
  change ((r g).β V).hom ≫ _ ≫ 𝟙 _ = _
  rw [comp_id]
  exact (r g).twist_hom (t g) V

theorem twisted_swap (g : G) (V W : D) (f : V ⊗ W ≅ W ⊗ V) :
    CrossingSquare (crossTests ((I).mapIso f) (((r g).twist (t g)).β V).symm)
      (crossTests (((r g).twist (t g)).β V).symm ((I).mapIso f))
      (((r g).twist (t g)).β W).inv := by
  let a := (r g).twist (t g)
  apply rotate (a.β V) (a.β W) ((I).mapIso f)
  have e : CrossingSquare (a.β (V ⊗ W)) (a.β (W ⊗ V)) ((I).map f.hom) := a.naturality f.hom
  have h (A B : D) : a.β (A ⊗ B) = crossTests (a.β A) (a.β B) :=
    Iso.ext (RelativeCenter.inclusion_hexagon ⟨_,a⟩ A B)
  rw [h,h] at e
  exact e

variable (c : BraidedCategory (γ.Component 1))
def LineMixed : Prop := ∀ (g h : G) (V : D),
  ((P.centralFactor r g h).2.β V).hom ≫ (defect t g h).app V ▷ (P.factor g h) =
    (β_ V (P.factor g h)).inv

theorem twisted_product (hm : P.LineMixed r t c) (g h : G) (V : D) :
    CrossingSquare (crossTests ((I).mapIso (β_ V (P.factor g h)))
      (((r (g*h)).twist (t (g*h))).β V).symm)
      (crossTests (((r g).twist (t g)).β V).symm (((r h).twist (t h)).β V).symm)
      (P.factorIso g h).hom := by
  let a := P.relativeFactor r g h
  let a' := neutralRelative (reverseBraiding (D)) (P.factor g h)
  have ha : (a.2.β V).hom ≫ (I).map ((defect t g h).app V) ▷ a.1 = (a'.β V).hom :=
    congrArg (fun f => f.hom) (hm g h V)
  have eq : (t (g*h)).app V ≫ (defect t g h).app V = (t h).app V ≫ (t g).app V := by
    rw [defect,TensorIdentityAut.mul_app,TensorIdentityAut.mul_app,TensorIdentityAut.app_inv_assoc]
  have e := intertwine_change V _ _ _ _ (P.relativeFactorIso r g h).hom.f
    ((P.relativeFactorIso r g h).hom.comm V)
    ha ((r (g*h)).twist_hom (t (g*h)) V) ((r g).twist_hom (t g) V)
    ((r h).twist_hom (t h) V) eq
  change CrossingSquare (crossTests (a'.β V).symm _) _ _
  rw [inverse_product,inverse_product,← P.forget_relativeFactorIso r g h]
  exact CrossingSquare.inverse e

/-- A row starting with a neutral object, or an inverse column by using
the reverse braiding. -/
def neutralGenerator (hm : P.LineMixed r t c) (V : D) : P.GeneratorCrossing V.obj where
  neutral := neutralRelative c V
  line g := (((r g).twist (t g)).β V).symm
  move W g := (((r g).twist (t g)).β W).symm
  swap W g := P.twisted_swap r t g V W (β_ V W)
  product g h := P.twisted_product r t c hm g h V

end Frame

end CatLib.FusionGrading
