/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:00:40 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.TensorCategory.Module.ModuleBaseChange
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # A lax braided functor on relative module tensors

Given `F : C ⥤ D`, the composite `FM ⊗ FN ⟶ F(M ⊗ N) ⟶ F(M ⊗_A N)`
is balanced over `F(A)`. It induces the tensor comparison for the functor
on modules over a commutative algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.LaxBraided] (A : CommMon C)
local notation "G" => laxImage F A.toMon

@[reassoc] theorem laxImage_leftAction (N : RightModules A.X) :
    ((G).obj N).action.braidedLeftAction = μ F A.X N.A ≫ F.map N.action.braidedLeftAction := by
  change (β_ (F.obj A.X) (F.obj N.A)).hom ≫ μ F N.A A.X ≫ F.map N.a =
    μ F A.X N.A ≫ F.map ((β_ A.X N.A).hom ≫ N.a)
  rw [← Category.assoc, ← Functor.LaxBraided.braided, Functor.map_comp, Category.assoc]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local instance sourceComm : IsCommMonObj A.toMon.X := A.comm
local instance imageComm : IsCommMonObj (F.mapMon.obj A.toMon).X := (F.mapCommMon.obj A).comm

omit [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)] in
theorem laxImage_balanced (M N : RightModules A.X) :
    ((G).obj M).a ▷ (F.obj N.A) ≫ μ F M.A N.A ≫ F.map (tensorQuotient M N) =
    (α_ _ _ _).hom ≫ F.obj M.A ◁ ((G).obj N).action.braidedLeftAction ≫ μ F M.A N.A ≫ F.map (tensorQuotient M N) := by
  rw [laxImage_leftAction, whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← Functor.map_comp]
  change (μ F M.A A.X ≫ F.map M.a) ▷ F.obj N.A ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← Functor.map_comp, tensorQuotient_balanced,
    Functor.map_comp, Functor.LaxMonoidal.associativity_assoc]
  rfl

/-- The comparison `FM ⊗_{FA} FN ⟶ F(M ⊗_A N)` is a map of `FA`-modules. -/
def laxImageTensorator (M N : RightModules A.X) : (G).obj M ⊗ (G).obj N ⟶ (G).obj (M ⊗ N) := by
  let q := tensorQuotient ((G).obj M) ((G).obj N)
  let t := tensorDesc ((G).obj M) ((G).obj N) _ (laxImage_balanced F A M N)
  have fac : q ≫ t = μ F M.A N.A ≫ F.map (tensorQuotient M N) := tensorQuotient_desc ..
  refine ⟨t, ?_⟩
  apply (cancel_epi (q ▷ F.obj A.X)).mp
  change _ ≫ t ▷ F.obj A.X ≫ μ F _ _ ≫ F.map (M ⊗ N).a = _ ≫ _ ≫ t
  rw [← comp_whiskerRight_assoc, fac, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    ← Functor.map_comp, tensorQuotient_action, Functor.map_comp,
    Functor.LaxMonoidal.associativity_assoc]
  dsimp only [q]
  erw [tensorQuotient_action_assoc ((G).obj M) ((G).obj N), fac]
  change _ = (α_ _ _ _).hom ≫ F.obj M.A ◁ (μ F N.A A.X ≫ F.map N.a) ≫ μ F M.A N.A ≫ _
  erw [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, Functor.map_comp]

@[reassoc] theorem quotient_laxImageTensorator (M N : RightModules A.X) :
    tensorQuotient ((G).obj M) ((G).obj N) ≫ (laxImageTensorator F A M N).f =
      μ F M.A N.A ≫ F.map (tensorQuotient M N) :=
  tensorQuotient_desc _ _ _ (laxImage_balanced F A M N)

end CatLib.RightModules
