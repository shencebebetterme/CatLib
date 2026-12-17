/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:56:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualAction
public import CatLib.TensorCategory.Module.FunctorCokernel

/-! # Detecting cokernels in the dual category by evaluation

Use the criterion for right-exact module functors and forget the
reversal of the monoidal product. This does not change the underlying
category or its colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M : Type*} [Category* C] [MonoidalCategory C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ X : C, (actionLeft M X).Additive]

local notation "D" => DualModuleCategory C M k

instance actionRight_additive (m : M) : (actionRight D m).Additive where
  map_add := by intros; rfl

instance actionRight_linear [∀ X : C, (actionLeft M X).Linear k] (m : M) :
    (actionRight D m).Linear k where
  map_smul _ _ := rfl

variable {X Y Z : DualModuleCategory C M k} {f : X ⟶ Y} {g : Y ⟶ Z}

omit [∀ X : C, (actionLeft M X).Additive] in
/-- Pointwise epimorphisms are epimorphisms among module transformations. -/
theorem epiOfPointwise (g : Y ⟶ Z) (h : ∀ m : M, Epi ((actionRight D m).map g)) : Epi g where
  left_cancellation {W} a b w := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let := h m
    apply (cancel_epi ((actionRight D m).map g)).mp
    exact congrArg (fun t : Y ⟶ W => t.unmop.hom.hom.app m) w

/-- Evaluation at all objects jointly reflects a cokernel in the dual.
The result applies also when the acting and acted-on categories have
different Hom universes. -/
def isColimitOfPointwise (w : f ≫ g = 0)
    (hp : ∀ m : M, IsColimit ((CokernelCofork.ofπ g w).map (actionRight D m))) :
    IsColimit (CokernelCofork.ofπ g w) := by
  let U := (unmopEquiv (RightExactModuleFunctor C M M k)).functor
  let : U.Additive := inferInstanceAs (unmopFunctor _).Additive
  apply isColimitOfReflects U
  refine (CokernelCofork.isColimitMapCoconeEquiv (CokernelCofork.ofπ g w) U).symm ?_
  exact RightExactModuleFunctor.isColimitOfPointwise
    (show U.map f ≫ U.map g = 0 by rw [← U.map_comp, w, U.map_zero]) hp

end CatLib.DualModuleCategory
