/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:17:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedPrecomposition
public import CatLib.TensorCategory.Module.RightLinearOpposite
public import CatLib.TensorCategory.Module.BalancedCentralTranslations

/-! # The two outer lineators of a pulled-back pairing

The slices are the composites `F ⋙ B(-,Gn)` and `G ⋙ B(Fm,-)`.
Transport across equality of functors keeps the composite lineators
unchanged on objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Transport a module structure through an equality of underlying functors.
The formula reduces to the original lineator when the objects agree by definition. -/
theorem ModuleFunctor.exists_linear_of_eq {C M P : Type*} [Category* C] [Category* M] [Category* P]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C P]
    (F : ModuleFunctor C M P) (J : M ⥤ P) (h : J = F.toFunctor) :
    ∃ t : J.LeftLinear C, letI := t; ∀ (X : C) (m : M), μₗ J X m =
      eqToHom (congrArg (fun (K : M ⥤ P) => X ⊙ₗ K.obj m) h) ≫ μₗ F.toFunctor X m ≫
        eqToHom (congrArg (fun (K : M ⥤ P) => K.obj (X ⊙ₗ m)) h.symm) := by
  subst J
  exact ⟨F.linear, by intros; simp⟩

namespace BalancedBifunctor.OuterActions
variable {C D E M N P M' N' : Type*}
    [Category* C] [Category* D] [Category* E] [Category* M] [Category* N]
    [Category* P] [Category* M'] [Category* N']
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [MonoidalLeftAction D N']
    [MonoidalRightAction E N']
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    [BimoduleCategory C D M'] [BimoduleCategory D E N']
    {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)
    (F : BimoduleFunctor C D M' M) (G : BimoduleFunctor D E N' N)
local notation "T" => F.toFunctor
local notation "U" => G.toFunctor
local notation "Fm" m:max => F.toFunctor.obj m
local notation "Gn" n:max => G.toFunctor.obj n
local notation "B'" => B.precompose F.asRight.toFunctor G.toFunctor

include A in
/-- On a fixed second argument, the left lineator is the composite
`X · B(Fm,Gn) → B(X · Fm,Gn) → B(F(X · m),Gn)`. -/
theorem pull_left (n : N') :
    ∃ t : ((B').first n).LeftLinear C, letI := t; ∀ X m,
      μₗ ((B').first n) X m =
        (A.leftIso X (Fm m) (Gn n)).hom ≫ (B.first (Gn n)).map (μₗ T X m) := by
  let := A.leftLinear (Gn n)
  let H : ModuleFunctor C M P := ⟨B.first (Gn n)⟩
  let J := F.toModuleFunctor.comp H
  obtain ⟨t,h⟩ := J.exists_linear_of_eq ((B').first n) (B.precompose_first F.asRight.toFunctor G.toFunctor n)
  refine ⟨t, fun X m => ?_⟩
  have e := h X m
  change _ = 𝟙 _ ≫ μₗ J.toFunctor X m ≫ 𝟙 _ at e
  erw [Category.id_comp, Category.comp_id] at e
  exact e

include A in
/-- On a fixed first argument, the right lineator is the corresponding
composite through `B(Fm,Gn · Y)`. -/
theorem pull_right (m : M') :
    ∃ t : ((B').second m).RightLinear E, letI := t; ∀ n Y,
      μᵣ ((B').second m) n Y =
        (A.rightIso (Fm m) (Gn n) Y).hom ≫ (B.second (Fm m)).map (μₗ U (mop Y) n) := by
  let := A.rightLinear (Fm m)
  let J := G.asRight.comp (ModuleFunctor.ofRightLinear E (B.second (Fm m)))
  obtain ⟨t,h⟩ := J.exists_linear_of_eq ((B').second m) (B.precompose_second F.asRight.toFunctor G.toFunctor m)
  let R : ModuleFunctor Eᴹᵒᵖ N' P := { toFunctor := (B').second m, linear := t }
  refine ⟨R.toRightLinear, fun n Y => ?_⟩
  have e := h (mop Y) n
  change _ = 𝟙 _ ≫ μₗ J.toFunctor (mop Y) n ≫ 𝟙 _ at e
  erw [Category.id_comp, Category.comp_id] at e
  exact e

omit [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory C E P]

theorem first_map {m m' : M'} (f : m ⟶ m') (n : N') :
    ((B').first n).map f = (B.first (Gn n)).map ((T).map f) := by
  change B.toFunctor.map ((T).map f ×ₘ (U).map (𝟙 n)) = _
  rw [G.toFunctor.map_id]
  rfl

theorem second_map (m : M') {n n' : N'} (f : n ⟶ n') :
    ((B').second m).map f = (B.second (Fm m)).map ((U).map f) := by
  change B.toFunctor.map ((T).map (𝟙 m) ×ₘ (U).map f) = _
  rw [F.toFunctor.map_id]
  rfl

end BalancedBifunctor.OuterActions
end CatLib
