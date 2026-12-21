/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:54:43 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Cancellation

/-! # One-sided sections for the action on a full module subcategory -/
@[expose] public section
noncomputable section
namespace CatLib.SubcategoryAction
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
    {U V : C} (e : U ⊗ V ≅ 𝟙_ C)

attribute [local instance] left right submodule
variable {D L : ObjectProperty C} [D.IsMonoidal] [RestrictedTensor.RightStable D L]
    {N Q : ObjectProperty M} [Stable D N]
    (mul : ∀ {X}, L X → D (V ⊗ X)) (pull : ∀ {m}, Q m → N (V ⊙ₗ m))
    (act : ∀ {X m}, L X → N m → Q (X ⊙ₗ m))

def backAction : Q.FullSubcategory ⥤ N.FullSubcategory :=
  N.lift (Q.ι ⋙ actionLeft M V) (fun m => pull m.property)

instance backAction_additive [Preadditive M] [(actionLeft M V).Additive] :
    (backAction pull).Additive where
  map_add := by
    intros
    apply N.hom_ext
    exact (actionLeft M V).map_add

instance backAction_linear (k : Type*) [Field k] [Preadditive M] [Linear k M]
    [(actionLeft M V).Linear k] : (backAction pull).Linear k where
  map_smul {X Y} f r := by
    apply N.hom_ext
    exact (actionLeft M V).map_smul r f.hom

def splitting : BalancedBifunctor.Splitting
    (balanced D N (Stable.closed (D := D))) L Q where
  U := U
  S := D.lift (L.ι ⋙ tensorLeft V) (fun X => mul X.property)
  R := backAction pull
  closed p c := RestrictedTensor.RightStable.tensor p c.property
  act p n := act p n.property
  z := NatIso.ofComponents (fun X => insert e X.obj)
    (fun {_ _} f => insert_natural e f.hom)
  v := NatIso.ofComponents (fun m => expand e m.obj) (by
    intro m n f
    change f.hom ≫ (expand e n.obj).hom = (expand e m.obj).hom ≫ (𝟙 U ⊙ₗₘ (V ⊴ₗ f.hom))
    rw [id_actionHom,expand_natural])
  τ {X} _ c := D.isoMk (α_ V X c.obj).symm
  z_tensor {X} _ c := insert_tensor e X c.obj
  w {X} _ n := N.isoMk (αₗ V X n.obj)
  natural {_ _} _ _ f {_ _} g := N.hom_ext (rotate (V := V) f g.hom)
  assoc {X} _ c n := N.hom_ext (rotate_tensor V X c.obj n.obj)
  triangle {X} _ n := by
    change ((insert e X).hom ⊙ₗₘ 𝟙 n.obj) ≫ (αₗ U (V ⊗ X) n.obj).hom ≫
      (𝟙 U ⊙ₗₘ (αₗ V X n.obj).hom) = (expand e (X ⊙ₗ n.obj)).hom
    rw [id_actionHom,actionHom_id,expand_action]

end CatLib.SubcategoryAction
