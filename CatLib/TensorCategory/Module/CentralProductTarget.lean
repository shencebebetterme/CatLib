/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:32:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleTensorTarget
public import CatLib.TensorCategory.Module.BalancedCentralTranslations
public import CatLib.TensorCategory.Module.CompatibleTranslations

/-!
# Changing targets in central products

A bimodule functor `T` carries the composite comparison on `B(m,n)` to the
one on `T(B(m,n))`, using the two lineators of `T`. This tracks the actual
isomorphism of central translations, including its value on every pure tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D E M N P Q : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P] [Category* Q]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [MonoidalLeftAction C Q] [MonoidalRightAction E Q]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P] [BimoduleCategory C E Q]

namespace BalancedBifunctor.OuterActions
variable {B : BalancedBifunctor D M N P} (A : B.OuterActions C E) (T : BimoduleFunctor C E P Q)
local notation "J" => T.toFunctor
local notation "b" m:max n:max => B.toFunctor.obj (m,n)

variable {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))
    (h : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E))
    (Z : Center C) (m : M) (n : N)
local notation "w" => Sigma.fst (G.obj (F.obj Z))

/-- Postcomposing the pairing conjugates its comparison by the two lineators. -/
@[reassoc] theorem centralIso_postcompose :
    ((A.postcompose T).centralIso e h Z m n).hom ≫ μₗ J (mop w) (b m n) =
      μₗ J Z.1 (b m n) ≫ (J).map (A.centralIso e h Z m n).hom := by
  apply (cancel_mono ((J).map (A.rightIso m n w).hom)).mp
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, A.centralIso_right, Functor.map_comp]
  change ((A.postcompose T).centralIso e h Z m n).hom ≫
    ((A.postcompose T).rightIso m n w).hom = _
  rw [centralIso_right]
  change (μₗ J Z.1 (b m n) ≫ (J).map (A.leftIso Z.1 m n).hom) ≫
      (J).map _ ≫ (J).map _ ≫ (J).map _ = _
  rw [Category.assoc, ← (J).map_comp, ← (J).map_comp]
  rfl

include T in
/-- A comparison on the new target is the desired one on pure tensors
if it is intertwined by `T` with the original comparison. -/
theorem postcompose_comparison
    {a : CentralTranslationComparison P ((F ⋙ G) ⋙ CenterOpposite.functor E)}
    {c : CentralTranslationComparison Q ((F ⋙ G) ⋙ CenterOpposite.functor E)}
    (ha : (a.iso Z (b m n)).hom = (A.centralIso e h Z m n).hom)
    (ht : a.PreservedBy c T) :
    (c.iso Z ((J).obj (b m n))).hom = ((A.postcompose T).centralIso e h Z m n).hom := by
  apply (cancel_mono (μₗ J (mop w) (b m n))).mp
  rw [centralIso_postcompose, ← ha]
  exact (ht Z (b m n)).symm

end BalancedBifunctor.OuterActions
end CatLib
