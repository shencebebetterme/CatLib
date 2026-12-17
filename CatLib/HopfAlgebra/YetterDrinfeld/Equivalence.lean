/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:43:05 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Category
public import CatLib.HopfAlgebra.YetterDrinfeld.Lift
public import CatLib.CategoryTheory.Linear.ChosenInverse

/-! # Central comodules and Yetter–Drinfeld modules (EGNO 7.15.3)

The inverse uses the half-braiding obtained from the given action. Recovering
its action gives the original one, so the counit is the identity on the
underlying comodule. We keep this particular choice of lifts in the equivalence
so that its transported tensor product can be computed on vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeldModule

open CategoryTheory FiniteRightComodule
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K] (h : HasBijectiveAntipode k K)
local notation "C" => FiniteRightComodule k (Coopposite K)
local notation "Y" => YetterDrinfeldModule k K

/-- Use the action to build the inverse half-braiding on the very same comodule. -/
def toCenterObj (X : Y) : Center C :=
  YetterDrinfeld.lift k K h X.comodule X.ρ X.compatible

/-- The recovered operator agrees with the specified one. -/
theorem action_toCenterObj (X : Y) :
    YetterDrinfeld.action k (Coopposite K) (toCenterObj k K h X) = X.ρ :=
  YetterDrinfeld.action_lift k K h X.comodule X.ρ X.compatible

/-- The counit of the comparison is the identity of the underlying comodule. -/
def fromCenterIso (X : Y) : (fromCenter k K).obj (toCenterObj k K h X) ≅ X where
  hom := ⟨𝟙 X.comodule, fun a x =>
    LinearMap.congr_fun (DFunLike.congr_fun (action_toCenterObj k K h X) (Coopposite.of a)) x⟩
  inv := ⟨𝟙 X.comodule, fun a x =>
    (LinearMap.congr_fun (DFunLike.congr_fun (action_toCenterObj k K h X) (Coopposite.of a)) x).symm⟩
  hom_inv_id := hom_ext (Category.id_comp _)
  inv_hom_id := hom_ext (Category.id_comp _)

/-- The comparison equivalence, with the inverse fixed by the left action. -/
def equivalence : Center C ≌ Y :=
  equivalenceOfLifts (fromCenter k K) (fromCenterFullyFaithful k K)
    (toCenterObj k K h) (fromCenterIso k K h)

/-- The inverse functor from Yetter–Drinfeld modules to central left comodules. -/
abbrev toCenter : Y ⥤ Center C := (equivalence k K h).inverse

@[simp] theorem equivalence_functor : (equivalence k K h).functor = fromCenter k K := rfl

@[simp] theorem toCenter_obj_fst (X : Y) : ((toCenter k K h).obj X).1 = X.comodule := rfl

@[simp] theorem toCenter_map_f {X W : Y} (f : X ⟶ W) :
    ((toCenter k K h).map f).f = f.f := by
  change 𝟙 X.comodule ≫ f.f ≫ 𝟙 W.comodule = f.f
  simp

@[simp] theorem counitIso_hom_f (X : Y) :
    ((equivalence k K h).counitIso.hom.app X).f = 𝟙 X.comodule := rfl

@[simp] theorem unitIso_hom_f (Z : Center C) :
    ((equivalence k K h).unitIso.hom.app Z).f = 𝟙 Z.1 := rfl

instance : (equivalence k K h).functor.Additive :=
  inferInstanceAs (fromCenter k K).Additive

instance : (equivalence k K h).functor.Linear k :=
  inferInstanceAs ((fromCenter k K).Linear k)

/-- The crossing of a lifted object is the given action applied to the left coaction. -/
theorem gamma_toCenter (Z : Y) (X : C) (x : X.obj) (z : Z.comodule.obj) :
    YetterDrinfeld.gamma k (Coopposite K) ((toCenter k K h).obj Z) X (x ⊗ₜ[k] z) =
      YetterDrinfeld.actFirst k K Z.ρ z (X.leftCoaction.coact x) :=
  YetterDrinfeld.gamma_lift k K h Z.comodule Z.ρ Z.compatible X x z

end CatLib.YetterDrinfeldModule
