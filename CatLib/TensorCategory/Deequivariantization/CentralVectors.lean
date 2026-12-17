/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:25:43 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.DescentMonoidal
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Vectors in free modules over central algebras

A central column `s : A ⟶ Z ⊗ A` which is right `A`-linear is a vector
of the free module `L(Z)`. It intertwines the transported half-braiding of
`Z` with the unit crossing. This expresses centrality using the relative
tensor product, without a braiding on the ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralMonObj
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
    (A : C) [MonObj A] [CentralMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local notation "T" => rightModuleMonad A
local notation "L" => Monad.free (T)
local notation "I" => (𝟙_ (RightModules A))

/-- The canonical quotient followed by the free tensorator crosses the
middle copy of `A` through the second factor and then multiplies. -/
@[reassoc] theorem tensorQuotient_free_μ (X Y : C) :
    tensorQuotient ((L).obj X) ((L).obj Y) ≫ (μ (L) X Y).f =
      (α_ X A (Y ⊗ A)).hom ≫ X ◁ leftAction (RightModules.action ((L).obj Y)) ≫ (α_ X Y A).inv := by
  let M := (L).obj X
  let N := (L).obj Y
  have h : (μ (L) X Y).f ≫ (δ (L) X Y).f = 𝟙 _ :=
    congrArg Monad.Algebra.Hom.f (μ_δ (L) X Y)
  have : IsIso (δ (L) X Y).f := inferInstanceAs (IsIso ((T).forget.map (δ (L) X Y)))
  apply (cancel_mono (δ (L) X Y).f).mp
  erw [Category.assoc, h, Category.comp_id, free_δ_carrier, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← tensorQuotient_balanced M N, ← comp_whiskerRight_assoc]
  have unit : (T).η.app X ▷ A ≫ M.a = 𝟙 _ := (T).right_unit X
  erw [unit, id_whiskerRight, Category.id_comp]

/-- On free modules the map obtained by inserting a vector
`s : 𝟙 ⟶ L(Z)` on the right is `X ◁ s` on carriers. -/
theorem free_tensor_vector (X Z : C) (s : (I) ⟶ (L).obj Z) :
    ((ρ_ ((L).obj X)).inv ≫ (L).obj X ◁ s ≫ μ (L) X Z).f =
      X ◁ s.f ≫ (α_ X Z A).inv := by
  rw [Functor.OplaxMonoidal.right_unitality (L) X]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc]
  let f := η (L) ≫ s
  change (ρ_ X).inv ▷ A ≫ (δ (L) X (𝟙_ C)).f ≫ ((L).obj X ◁ f).f ≫ (μ (L) X Z).f = _
  rw [free_δ_carrier, Category.assoc, Category.assoc, ← id_tensorHom,
    tensorQuotient_natural_assoc, tensorQuotient_free_μ]
  change _ ≫ _ ≫ _ ≫ (𝟙 (X ⊗ A) ⊗ₘ f.f) ≫ _ = _
  erw [id_tensorHom, ← whisker_exchange_assoc]
  change _ ≫ _ ≫ X ◁ f.f ≫ ((ρ_ X).inv ≫ X ◁ MonObj.one (X := A)) ▷ (Z ⊗ A) ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc]
  erw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, leftAction_unit]
  dsimp only [f]
  rw [free_η]
  change _ ≫ _ ≫ X ◁ ((λ_ A).hom ≫ s.f) ≫ (ρ_ X).inv ▷ _ ≫ _ = _
  monoidal

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] in
/-- On the generator of a free module the left action returns the
half-braiding `A ⊗ X ≅ X ⊗ A`. -/
@[reassoc] theorem leftAction_generator (X : C) :
    A ◁ (T).η.app X ≫ leftAction (RightModules.action ((L).obj X)) =
      ((crossing A).β X).hom := by
  change A ◁ (T).η.app X ≫ ((crossing A).β ((T).obj X)).hom ≫ (T).μ.app X = _
  rw [HalfBraiding.naturality_assoc]
  erw [(show (T).η.app X ▷ A ≫ (T).μ.app X = 𝟙 _ from (T).right_unit X), Category.comp_id]
  rfl

/-- Inserting `s` on the left and evaluating on generators moves the
function coordinate across `X` by the central crossing. -/
theorem vector_tensor_free (X Z : C) (s : (I) ⟶ (L).obj Z) :
    (T).η.app X ≫ ((λ_ ((L).obj X)).inv ≫ s ▷ (L).obj X ≫ μ (L) Z X).f =
      (λ_ X).inv ≫ (MonObj.one (X := A) ≫ s.f) ▷ X ≫
        (α_ Z A X).hom ≫ Z ◁ ((crossing A).β X).hom ≫ (α_ Z X A).inv := by
  have ins : (λ_ ((L).obj X)).inv.f =
      (λ_ ((L).obj X).A).inv ≫ MonObj.one (X := A) ▷ ((L).obj X).A ≫
      tensorQuotient (I) ((L).obj X) := by
    have u := Functor.LaxMonoidal.left_unitality (T).forget ((L).obj X)
    rw [forget_tensorator] at u
    have eta : ε (T).forget = MonObj.one (X := A) := by
      change MonObj.one (X := A) ≫ (𝟙 _ ≫ 𝟙 _) = _; simp
    rw [eta] at u
    apply (cancel_mono ((T).forget.map (λ_ ((L).obj X)).hom)).mp
    change ((T).forget.map (λ_ ((L).obj X)).inv) ≫ _ = _
    rw [← (T).forget.map_comp, Iso.inv_hom_id, (T).forget.map_id]
    simp only [Category.assoc]
    erw [← u, Iso.inv_hom_id]
    rfl
  change _ ≫ (λ_ ((L).obj X)).inv.f ≫ (s ▷ (L).obj X).f ≫ (μ (L) Z X).f = _
  rw [ins, ← tensorHom_id s, Category.assoc, Category.assoc,
    tensorQuotient_natural_assoc, tensorQuotient_free_μ]
  change _ ≫ _ ≫ _ ≫ (s.f ⊗ₘ 𝟙 ((L).obj X).A) ≫ _ = _
  erw [tensorHom_id, ← comp_whiskerRight_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    leftAction_generator]
  rfl

/-- A right-linear central column intertwines the crossing of `L(Z)`
with the canonical crossing of the tensor unit on all free objects. -/
theorem vector_central (Z : Center C) (s : (I) ⟶ (L).obj Z.1)
    (hs : ∀ Y : C, s.f ▷ Y ≫
      (RelativeHalfBraiding.crossProduct (Z.2.β Y) ((crossing A).β Y)).hom =
      ((crossing A).β Y).hom ≫ Y ◁ s.f) (X : C) :
    s ▷ (L).obj X ≫ (RelativeHalfBraiding.mapCrossing (L) (Z.2.β X)).hom =
      (λ_ ((L).obj X)).hom ≫ (ρ_ ((L).obj X)).inv ≫ (L).obj X ◁ s := by
  apply (cancel_epi (λ_ ((L).obj X)).inv).mp
  apply (cancel_mono (μ (L) X Z.1)).mp
  rw [RelativeHalfBraiding.mapCrossing_hom, Iso.inv_hom_id_assoc]
  simp only [Category.assoc, δ_μ, Category.comp_id]
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  change (T).η.app X ≫ ((λ_ ((L).obj X)).inv ≫ s ▷ (L).obj X ≫
      μ (L) Z.1 X ≫ (L).map (Z.2.β X).hom).f =
    (T).η.app X ≫ ((ρ_ ((L).obj X)).inv ≫ (L).obj X ◁ s ≫ μ (L) X Z.1).f
  rw [free_tensor_vector]
  have e := congrArg (fun f => (λ_ X).inv ≫ MonObj.one (X := A) ▷ X ≫ f ≫
    (α_ X Z.1 A).inv) (hs X)
  simp only [RelativeHalfBraiding.crossProduct, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, one_assoc, Iso.inv_hom_id_assoc] at e
  rw [← Category.assoc (s ▷ _), ← Category.assoc]
  change (T).η.app X ≫ (((λ_ ((L).obj X)).inv ≫ s ▷ (L).obj X ≫ μ (L) Z.1 X).f ≫
    (Z.2.β X).hom ▷ A) = _
  rw [← Category.assoc, vector_tensor_free]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (ρ_ X).inv] at e
  exact e

end CatLib.CentralMonObj
