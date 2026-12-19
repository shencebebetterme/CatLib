/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:28:16 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CenterTables
public import CatLib.TensorCategory.Center.RelativeBraidingComparison

/-! # The two mixed crossing constraints on central factors -/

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

open RelativeCenter
local notation "R" => RelativeCenter (I)

def defect (t : G → TensorIdentityAut (D)) (g h : G) : TensorIdentityAut (D) :=
  (t (g*h))⁻¹ * (t h * t g)

theorem relativeFactor_inv (g h : G) : IsTensorInvertible (P.relativeFactor r g h).1 :=
  ((P.inv g).tensor (P.inv h)).tensor ((P.inv (g*h)).dual ((P.X (g*h))ᘁ : C))

variable (b : BraidedCategory C)

theorem factor_comparison (g h : G) (V : D) :
    ((P.relativeFactor r g h).comparison (P.relativeFactor_inv r g h)).hom.app V =
      (defect (P.theta r P.central) g h).app V := by
  have e := comparison_iso
    ((P.relativeFactor_inv r g h).tensor (P.inv (g*h))) ((P.inv g).tensor (P.inv h))
    (P.relativeFactorIso r g h) V
  rw [comparison_tensor (X := P.relativeFactor r g h) (Y := P.relativeLine r (g*h))
    (P.relativeFactor_inv r g h) (P.inv (g*h)),comparison_tensor (X := P.relativeLine r g)
      (Y := P.relativeLine r h) (P.inv g) (P.inv h)] at e
  let t := P.theta r P.central
  change (t (g*h)).app V ≫ _ = (t h).app V ≫ (t g).app V at e
  change _ = (defect t g h).app V
  rw [defect,TensorIdentityAut.mul_app,TensorIdentityAut.mul_app,← e,
    TensorIdentityAut.inv_app_assoc]

/-- The defect of the upper family compares the central crossing
of the factor with the ambient braiding. -/
theorem factor_crossing (g h : G) (V : D) :
    (((P.centralFactor r g h).2.β V).hom ≫
      (defect (P.theta r P.central) g h).app V ▷ (P.factor g h)).hom =
        (β_ (P.factor g h).obj V.obj).hom := by
  have e := comparison_spec (P.relativeFactor r g h) (P.relativeFactor_inv r g h) V
  rw [P.factor_comparison r b] at e
  exact e

variable [IsMulCommutative G]

/-- Equations (5.3) and (5.4) in the convention recording the lower
crossing by its inverse. -/
def CenterTables.Mixed (c : BraidedCategory (D)) (s : P.CenterTables r) : Prop :=
  ∀ (g h : G) (V : D),
    (((P.centralFactor r g h).2.β V).hom ≫
      (defect s.upper g h).app V ▷ (P.factor g h) = (β_ (P.factor g h) V).hom) ∧
    (((P.centralFactor r g h).2.β V).hom ≫
      (defect s.lower g h).app V ▷ (P.factor g h) = (β_ V (P.factor g h)).inv)

theorem decodeCenter_mixed (c : BraidedCategory (D)) (ext : γ.ExtendsNeutral c b) :
    CenterTables.Mixed P r c (P.decodeCenter r b) := by
  intro g h V
  constructor
  · apply (γ.component k C 1).hom_ext
    exact (P.factor_crossing r b g h V).trans (congrArg Iso.hom (ext _ _))
  · apply (γ.component k C 1).hom_ext
    exact (P.factor_crossing r (reverseBraiding C) g h V).trans (congrArg Iso.inv (ext _ _))

theorem CenterTables.Coherent.mixed {c : BraidedCategory (D)} {s : P.CenterTables r}
    (h : s.Coherent c) : CenterTables.Mixed P r c s := by
  obtain ⟨v,e⟩ := (P.centerClassification r c).surjective ⟨s,h⟩
  have eq : P.decodeCenter r v.val = s := congrArg Subtype.val e
  rw [← eq]
  exact P.decodeCenter_mixed r v.val c v.property

end Frame

end CatLib.FusionGrading
