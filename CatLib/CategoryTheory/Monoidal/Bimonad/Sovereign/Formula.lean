/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:02:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Coproduct

/-! # Computing the Drinfeld element on generators -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)

variable (R : RMatrix T)

def bend {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) : X ⟶ Yᘁ :=
  tensorRightHomEquiv X Y (Yᘁ) (𝟙_ C) f ≫ (λ_ _).hom

theorem bend_cap {X Y : C} (f : X ⟶ Yᘁ) :
    bend (f ▷ Y ≫ ε_ Y (Yᘁ)) = f := by
  rw [bend,tensorRightHomEquiv_whiskerRight_comp_evaluation,assoc,Iso.inv_hom_id,comp_id]

theorem cap_bend {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    bend f ▷ Y ≫ ε_ Y (Yᘁ) = f := by
  apply (tensorRightHomEquiv X Y (Yᘁ) (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,bend,assoc,Iso.hom_inv_id,comp_id]

theorem bend_move {X Y Z : C} (g : Y ⟶ Z) (f : X ⊗ Z ⟶ 𝟙_ C) :
    bend (X ◁ g ≫ f) = bend f ≫ gᘁ := by
  conv_lhs => rw [← cap_bend f,whisker_exchange_assoc,← rightAdjointMate_comp_evaluation,
    ← assoc,← comp_whiskerRight,bend_cap]

theorem free_crossing (X : C) :
    letI := preferred l r
    letI := R.braiding
    (T.η.app X) ▷ ((T.obj X)ᘁ) ≫ (β_ (T.free.obj X) ((T.free.obj X)ᘁ)).hom.f =
      X ◁ (T.μ.app X)ᘁ ≫ R.R.app X ((T.obj (T.obj X))ᘁ) ≫ (l.app (T.obj X) ⊗ₘ 𝟙 _) := by
  let := preferred l r
  let := R.braiding
  change _ ≫ R.R.app (T.obj X) ((T.obj X)ᘁ) ≫
    ((T.map ((T.μ.app X)ᘁ) ≫ l.app (T.obj X)) ⊗ₘ T.μ.app X) = _
  erw [← tensorHom_id,← id_tensorHom,R.R.natural_assoc,R.R.natural_assoc,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,T.right_unit,T.map_id,
    T.map_id,id_comp,id_comp]
  rfl

/-- Equation (58). The bend inserts the coevaluation at the dual of T²X. -/
theorem explicit (X : C) :
    (drinfeld l r p R).app X =
      bend (R.R.app X ((T.obj (T.obj X))ᘁ) ≫
        (l.app (T.obj X) ⊗ₘ 𝟙 _) ≫ ε_ (T.obj X) ((T.obj X)ᘁ)) ≫
        p.iso.inv.app (T.obj (T.obj X)) ≫ T.μ.app X := by
  let := preferred l r
  let := R.braiding
  let M := T.free.obj X
  have h : (drinfeldIso M).hom.f ▷ ((T.obj X)ᘁ) ≫
      ε_ ((T.obj X)ᘁ) (((T.obj X)ᘁ)ᘁ) =
      (β_ M (Mᘁ)).hom.f ≫ ε_ (T.obj X) ((T.obj X)ᘁ) :=
    congrArg T.forget.map (drinfeldIso_evaluation M)
  change T.η.app X ≫ (drinfeldIso M).hom.f ≫ p.iso.inv.app (T.obj X) = _
  erw [← assoc,← bend_cap (Y := (T.obj X)ᘁ) (T.η.app X ≫ (drinfeldIso M).hom.f),
    comp_whiskerRight,assoc (T.η.app X ▷ _),h,← assoc (T.η.app X ▷ _),
    free_crossing l r R,assoc (X ◁ _),assoc (R.R.app _ _),bend_move,
    assoc (bend _)]
  exact congrArg (_ ≫ ·) (p.iso.inv.naturality (T.μ.app X))

end CatLib.Bimonad.Sovereign
