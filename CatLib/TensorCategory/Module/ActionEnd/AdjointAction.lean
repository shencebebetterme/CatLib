/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:51:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ModularFrobenius

/-! # The action of the adjoint end on tensor products -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500


def act (X : C) : A ⊗ X ⟶ X := (operations k C C).act.app X
def slide (X : C) : A ⊗ X ≅ X ⊗ A := (Z).2.β X

local notation "a" => act k C
local notation "b" => slide k C

theorem act_eval {D : C} (f : D ⟶ A) (X : C) :
    f ▷ X ≫ a X = (families k C D f).app X := operations_eval f X

theorem act_ext {D : C} {f g : D ⟶ A} (e : ∀ X, f ▷ X ≫ a X = g ▷ X ≫ a X) : f = g := by
  apply (families k C D).injective
  exact NatTrans.ext (funext fun X => by rw [← act_eval,← act_eval,e])

theorem proj_act (X : C) : π X = tensorRightHomEquiv _ X (Xᘁ) X (a X) := by
  rw [projection,← act_eval,id_whiskerRight,id_comp]

@[reassoc]
theorem act_nat {X Y : C} (f : X ⟶ Y) : A ◁ f ≫ a Y = a X ≫ f :=
  (operations k C C).act.naturality f

theorem act_tensor (X Y : C) :
    a (X ⊗ Y) = (α_ A X Y).inv ≫ (b X).hom ▷ Y ≫ (α_ X A Y).hom ≫ X ◁ a Y := by
  have eq := ((liftAdj k C C).counit.app (𝟙_ (DualModuleCategory C C k))).unmop.hom.comm X Y
  change (centralActionIso Z X Y).inv ≫ a (X ⊗ Y) = X ◁ a Y ≫ 𝟙 _ at eq
  rw [comp_id,Iso.inv_comp_eq] at eq
  exact eq.trans (by simp only [centralActionIso,Iso.trans_hom,assoc]; rfl)

section
variable [BraidedCategory C] (r : RibbonStructure C)

def twistElement : 𝟙_ C ⟶ A :=
  (families k C _).symm ((leftUnitorNatIso C).hom ≫ r.θ.hom)

@[reassoc]
theorem twistElement_act (X : C) :
    twistElement k C r ▷ X ≫ a X = (λ_ X).hom ≫ r.θ.hom.app X := by
  rw [act_eval,twistElement,Equiv.apply_symm_apply]
  rfl

@[reassoc]
theorem twist_act (X : C) :
    (twistOperator k C r).hom ▷ X ≫ a X = a X ≫ r.θ.hom.app X := by
  apply (tensorRightHomEquiv _ X (Xᘁ) X).injective
  rw [act_eval,← component,twist_spec,proj_act,tensorRightHomEquiv_naturality]

@[reassoc]
theorem inv_twist_act (X : C) :
    (twistOperator k C r).inv ▷ X ≫ a X = a X ≫ r.θ.inv.app X := by
  apply (cancel_epi (((twistOperator k C r).hom) ▷ X)).mp
  rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,id_comp,twist_act_assoc]
  simp

end
end CatLib.AdjointEnd
