/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:21:06 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneTransport
public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory

/-!
# The left action as a balanced bifunctor

A right module functor `F : N ⥤ C` gives a test on `N ⊠_C M`, sending
`(n,m)` to `F(n) ⊙ₗ m`. When `𝟙_ C` is a retract of `F(n)`, the test
detects every morphism of `M` at that single `n`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxRightLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {C M N P : Type*} [Category* C] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalRightAction C N]

/-- A right module functor is a left module functor for `Cᴹᵒᵖ`.
At `mop X` the new lineator is exactly `μᵣ F n X`. -/
def ModuleFunctor.ofRight {Q : Type*} [Category* Q] [MonoidalRightAction C Q]
    (F : N ⥤ Q) [F.RightLinear C] : ModuleFunctor Cᴹᵒᵖ N Q where
  toFunctor := F
  linear := {
    μₗ := fun X n => μᵣ F n X.unmop
    μₗ_naturality_left := fun f n => μᵣ_naturality_right F n f.unmop
    μₗ_naturality_right := fun X {_ _} f => μᵣ_naturality_left F f X.unmop
    μₗ_associativity := fun X Y n => μᵣ_associativity F n Y.unmop X.unmop
    μₗ_unitality := μᵣ_unitality F
    δₗ := fun X n => δᵣ F n X.unmop
    δₗ_naturality_left := fun f n => δᵣ_naturality_right F n f.unmop
    δₗ_naturality_right := fun X {_ _} f => δᵣ_naturality_left F f X.unmop
    δₗ_associativity := fun X Y n => δᵣ_associativity F n Y.unmop X.unmop
    δₗ_unitality_inv := δᵣ_unitality_inv F
    μₗ_comp_δₗ := fun X n => Functor.RightLinear.μᵣ_comp_δᵣ F n X.unmop
    δₗ_comp_μₗ := fun X n => Functor.RightLinear.δᵣ_comp_μᵣ F n X.unmop }

namespace BalancedBifunctor
variable (C M)

/-- The tensor action `C × M ⥤ M`, balanced by `(X ⊗ Y) ⊙ₗ m ≅ X ⊙ₗ (Y ⊙ₗ m)`. -/
def leftAction : BalancedBifunctor C C M M where
  toFunctor := {
    obj p := p.1 ⊙ₗ p.2
    map f := f.1 ⊙ₗₘ f.2
    map_id _ := by simp
    map_comp f g := actionHom_comp .. }
  balance X Y m := αₗ X Y m
  naturality f g h := actionAssocIso_hom_naturality f g h
  associativity X Y Z m := by
    change ((α_ X Y Z).inv ⊙ₗₘ 𝟙 m) ≫ (αₗ (X ⊗ Y) Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).hom =
      (αₗ X (Y ⊗ Z) m).hom ≫ (𝟙 X ⊙ₗₘ (αₗ Y Z m).hom)
    rw [actionHom_id, id_actionHom]
    apply (cancel_epi ((α_ X Y Z).hom ⊵ₗ m)).mp
    rw [hom_inv_actionHomLeft_assoc, associator_actionHom]
  unit X m := by
    change (αₗ X (𝟙_ C) m).hom ≫ (𝟙 X ⊙ₗₘ (λₗ[C] m).hom) = (ρ_ X).hom ⊙ₗₘ 𝟙 m
    rw [actionHom_id, id_actionHom, rightUnitor_actionHom]

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [Abelian M] [Linear k M]

/-- The balanced action inherits right exactness and linearity from the two translations. -/
theorem rightExact_leftAction
    (h₁ : ∀ m : M, rightExactLinear k C M (actionRight C m))
    (h₂ : ∀ X : C, rightExactLinear k M M (actionLeft M X)) :
    rightExactBalanced C C M M k (leftAction C M) := by
  let T := (leftAction C M).toFunctor
  constructor
  · intro m
    let R := actionRight C m
    let : PreservesFiniteColimits R := (h₁ m).1
    let : R.Linear k := (h₁ m).2
    let e : R ≅ Prod.sectL C m ⋙ T := NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      change (f ⊵ₗ m) ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊙ₗₘ 𝟙 m)
      simp)
    exact ⟨preservesFiniteColimits_of_natIso e, Functor.linear_of_iso k e⟩
  · intro X
    let L := actionLeft M X
    let : PreservesFiniteColimits L := (h₂ X).1
    let : L.Linear k := (h₂ X).2
    let e : L ≅ Prod.sectR X M ⋙ T := NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro m n f
      change (X ⊴ₗ f) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊙ₗₘ f)
      simp)
    exact ⟨preservesFiniteColimits_of_natIso e, Functor.linear_of_iso k e⟩

end BalancedBifunctor

/-- Whenever `𝟙 ⊲ X` is a retract, left translation by `X` is faithful. -/
theorem faithful_actionLeft_of_retract {X : C} (r : Retract (𝟙_ C) X) :
    (actionLeft M X).Faithful where
  map_injective {m m'} f g h := by
    change X ⊴ₗ f = X ⊴ₗ g at h
    have e := congrArg (fun a => (r.i ⊵ₗ m) ≫ a ≫ (r.r ⊵ₗ m')) h
    rw [← Category.assoc, ← Category.assoc, ← action_exchange, ← action_exchange,
      Category.assoc, Category.assoc, ← comp_actionHomLeft, r.retract,
      id_actionHomLeft, Category.comp_id, Category.comp_id, unit_actionHomRight,
      unit_actionHomRight, cancel_epi, cancel_mono] at e
    exact e

namespace RelativeDeligneTensorProduct
universe u v
variable {C N P : Type*} {M : Type u} [Category* C] [Category* N] [Category* P] [Category.{v} M]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalRightAction C N]
    {k : Type*} [Field k] [Abelian C] [Linear k C] [Abelian M] [Linear k M]
    [Abelian N] [Linear k N] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := N) (N := M) (P := P) k)

/-- A right-linear functor `F : N ⥤ C` with faithful action by `F(n)` makes
`T(n,−) : M ⥤ N ⊠_C M` faithful. The proof only uses the universal property
with target `M`, applied to `(n,m) ↦ F(n) ⊙ₗ m`. -/
theorem faithful_second_of_action
    (h₁ : ∀ m : M, rightExactLinear k C M (actionRight C m))
    (h₂ : ∀ X : C, rightExactLinear k M M (actionLeft M X))
    (F : N ⥤ C) [F.RightLinear C] (hF : rightExactLinear k N C F)
    (n : N) (a : (actionLeft M (F.obj n)).Faithful) :
    (T.tensor.obj.second n).Faithful := by
  let B : RightExactBalancedFunctor C C M M k :=
    ⟨_, BalancedBifunctor.rightExact_leftAction C M k h₁ h₂⟩
  let U := (BalancedBifunctor.restrictRightExact k (ModuleFunctor.ofRight (C := C) F) hF).obj B
  let e := BalancedBifunctor.forget.mapIso (T.liftIso U)
  constructor
  intro m m' f g eq
  apply (actionLeft M (F.obj n)).map_injective
  have a := e.hom.naturality (𝟙 n ×ₘ f)
  have b := e.hom.naturality (𝟙 n ×ₘ g)
  change (T.lift U).obj.map ((T.tensor.obj.second n).map f) ≫ e.hom.app (n,m') =
      e.hom.app (n,m) ≫ (F.map (𝟙 n) ⊙ₗₘ f) at a
  change (T.lift U).obj.map ((T.tensor.obj.second n).map g) ≫ e.hom.app (n,m') =
      e.hom.app (n,m) ≫ (F.map (𝟙 n) ⊙ₗₘ g) at b
  erw [eq, b, F.map_id, id_actionHom, id_actionHom, cancel_epi] at a
  exact a.symm

/-- A right-linear functor `F : N ⥤ C` with `𝟙` a retract of `F(n)` makes
`T(n,−) : M ⥤ N ⊠_C M` faithful. The proof only uses the universal property
with target `M`, applied to `(n,m) ↦ F(n) ⊙ₗ m`. -/
theorem faithful_second_of_retract
    (h₁ : ∀ m : M, rightExactLinear k C M (actionRight C m))
    (h₂ : ∀ X : C, rightExactLinear k M M (actionLeft M X))
    (F : N ⥤ C) [F.RightLinear C] (hF : rightExactLinear k N C F)
    (n : N) (r : Retract (𝟙_ C) (F.obj n)) :
    (T.tensor.obj.second n).Faithful :=
  T.faithful_second_of_action h₁ h₂ F hF n (faithful_actionLeft_of_retract r)

end RelativeDeligneTensorProduct
end CatLib
