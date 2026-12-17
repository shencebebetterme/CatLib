/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.InductionProjection
public import CatLib.Classification.RankTwo.Indicators.IndicatorDiagonal

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (endCrossing_projection endFamily_sum endFamily_component_ne endFamily_component_self)

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The last rank-two diagonal is an explicit scalar in the base category.
The formula uses only the adjoint transpose of an evaluation at T ⊗ X. -/
def firstIndicatorDiagonal (x : SimpleClass C) : 𝟙_ C ⟶ 𝟙_ C := by
  let V := x.rep
  let W := fun i : SimpleClass C => (i.rep ⊗ V) ⊗ i.repᘁ
  let T := ((W x)ᘁ : C)
  let F := inductionEndEquiv k (W x) V (biproduct.ι W x)
  let a := (α_ (W x) T V).hom ≫ F.app (T ⊗ V) ≫ (α_ T V V).hom
  exact η_ (W x) T ≫ (tensorRightHomEquiv (W x ⊗ T) V (Vᘁ) (T ⊗ (V ⊗ V))) a ≫
    (α_ T (V ⊗ V) (Vᘁ : C)).hom ≫ ε_ (W x) T

theorem induction_inverseTrace_eq_firstIndicatorDiagonal [RigidCategory (Center C)]
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (P : Presentation k C) :
    (r.trace (r.θ.inv.app (centralInductionObj k P.x.rep))).asHom.f = firstIndicatorDiagonal k P.x := by
  let V := P.x.rep
  let W := fun i : SimpleClass C => (i.rep ⊗ V) ⊗ i.repᘁ
  let Z := centralInductionObj k V
  let T := ((W P.x)ᘁ : C)
  have h := (induction_inverseTrace_nonunit_block k p r ht P).trans
    (centerDrinfeld_block Z (biproduct.ι W P.x) (biproduct.π W P.x))
  refine h.trans ?_
  change η_ (W P.x) T ≫ (biproduct.ι W P.x) ▷ T ≫ (endCrossingIso k T V).hom ≫
    T ◁ biproduct.π W P.x ≫ ε_ (W P.x) T = _
  rw [← Category.assoc _ _ (ε_ (W P.x) T), ← Category.assoc _ _ (ε_ (W P.x) T),
    endCrossing_projection k V T (biproduct.ι W P.x) P.x, Category.assoc]
  rfl

end CatLib.RankTwo
