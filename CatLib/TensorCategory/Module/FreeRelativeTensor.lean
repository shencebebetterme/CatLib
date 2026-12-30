/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:52:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.TensorByBimodule
public import CatLib.TensorCategory.Module.TransportActions
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Relative tensor product with a free module

The unit constraint on bimodules and the ordinary action lineator give
the comparison for every bimodule. This extends the free tensor
calculations of Ce Shen in `Condensation.FreeTensor` and
`Deequivariantization.CentralFree`.
-/

@[expose] public section
noncomputable section
namespace CatLib.tensorByBimodule
open CategoryTheory MonoidalCategory Limits MonObj MonoidalLeftAction Bimodule
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {A B : Mon C} (P : Bimod A B) (X : C)

local notation "T" => rightModuleMonad A.X
local notation "I" => right (Bimod.regular A)

/-- The balanced tensor of the free right `A`-module on `X` with `P`
is canonically `X ⊗ P` as a right `B`-module. -/
def freeTensorIso : X ⊙ₗ right P ≅ (tensorByBimodule P).obj ((T).free.obj X) :=
  (actionLeft (RightModules B.X) X).mapIso (rightIso (Bimod.leftUnitorBimod P)).symm ≪≫
    lineator P (I) X

/-- On carriers the forward isomorphism inserts the unit of the algebra
and then projects to the balanced product. -/
theorem freeTensorIso_hom :
    (freeTensorIso P X).hom.f = (T).η.app X ▷ P.X ≫ π P ((T).free.obj X) := by
  change (𝟙 X ⊗ₘ ((λ_ P.X).inv ≫ η[A.X] ▷ P.X ≫ π P (I))) ≫
    (underlyingLineator P (I) X).hom = _
  rw [id_tensorHom, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
    Category.assoc, π_lineator]
  change _ = ((ρ_ X).inv ≫ X ◁ η[A.X]) ▷ P.X ≫ π P (X ⊙ₗ I)
  monoidal

theorem free_isIso : IsIso ((T).η.app X ▷ P.X ≫ π P ((T).free.obj X)) := by
  rw [← freeTensorIso_hom]
  exact ((rightModuleMonad B.X).forget.mapIso (freeTensorIso P X)).isIso_hom

end CatLib.tensorByBimodule
