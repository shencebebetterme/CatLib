/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:22:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.SubcategoryAction
public import CatLib.TensorCategory.Module.RestrictedTensor
public import CatLib.TensorCategory.Module.LeftSlices
public import CatLib.TensorCategory.Module.ExactModuleConverse

/-! # The action on a pair of subcategories

For a subcategory `L` of the tensor category stable under tensoring
with `D` on both sides, the pairing `L × N → P` induced by the ambient
action is balanced over `D` and respects the left action of `D`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SubcategoryAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] left
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
    (D L : ObjectProperty C) [D.IsMonoidal] [RestrictedTensor.RightStable D L]
    (N P : ObjectProperty M)

/-- Stability of the module objects under restriction of the action. -/
class Stable : Prop where
  closed : ∀ (X : D.FullSubcategory) (n : M), N n → N (X.obj ⊙ₗ n)

@[instance_reducible] def submodule [Stable D N] : MonoidalLeftAction D.FullSubcategory N.FullSubcategory :=
  fullSubcategoryAction (C := D.FullSubcategory) N (Stable.closed (D := D))

attribute [local instance] submodule
variable [Stable D N] [Stable D P] (act : ∀ {X n}, L X → N n → P (X ⊙ₗ n))

/-- Restrict both arguments of the action and its values. -/
def pairing : BalancedBifunctor D.FullSubcategory L.FullSubcategory N.FullSubcategory P.FullSubcategory where
  toFunctor := {
    obj z := ⟨z.1.obj ⊙ₗ z.2.obj, act z.1.property z.2.property⟩
    map f := P.homMk (f.1.hom ⊙ₗₘ f.2.hom)
    map_id z := P.hom_ext ((BalancedBifunctor.leftAction C M).toFunctor.map_id (z.1.obj,z.2.obj))
    map_comp f g := P.hom_ext (actionHom_comp f.1.hom g.1.hom f.2.hom g.2.hom) }
  balance m x n := P.isoMk (αₗ m.obj x.obj n.obj)
  naturality f g h := P.hom_ext (actionAssocIso_hom_naturality f.hom g.hom h.hom)
  associativity m x y n := P.hom_ext
    ((BalancedBifunctor.leftAction C M).associativity m.obj x.obj y.obj n.obj)
  unit m n := P.hom_ext ((BalancedBifunctor.leftAction C M).unit m.obj n.obj)

local notation "B" => pairing D L N P act
variable [RestrictedTensor.LeftStable D L] [Abelian C]

@[instance_reducible] def linearSlice (n : N.FullSubcategory) :
    ((B).first n).LeftLinear D.FullSubcategory := by
  let F := (B).first n
  let G := (actionRightModuleFunctor (C := C) n.obj).toFunctor
  letI : F.LaxLeftLinear D.FullSubcategory := {
    μₗ A m := P.homMk (αₗ A.obj m.obj n.obj).inv
    μₗ_naturality_left := by
      intro A A' f m
      apply P.hom_ext
      change (f.hom ⊵ₗ (m.obj ⊙ₗ n.obj)) ≫ (αₗ _ _ _).inv =
        (αₗ _ _ _).inv ≫ ((f.hom ▷ m.obj) ⊙ₗₘ 𝟙 n.obj)
      rw [actionHom_id]
      exact μₗ_naturality_left G f.hom m.obj
    μₗ_naturality_right := by
      intro A m p f
      apply P.hom_ext
      change A.obj ⊴ₗ (f.hom ⊙ₗₘ 𝟙 n.obj) ≫ (αₗ _ _ _).inv =
        (αₗ _ _ _).inv ≫ ((A.obj ◁ f.hom) ⊙ₗₘ 𝟙 n.obj)
      rw [actionHom_id, actionHom_id]
      exact μₗ_naturality_right G A.obj f.hom
    μₗ_associativity := by
      intro A A' m
      apply P.hom_ext
      change (αₗ (A.obj ⊗ A'.obj) m.obj n.obj).inv ≫ ((α_ _ _ _).hom ⊙ₗₘ 𝟙 n.obj) = _
      rw [actionHom_id]
      exact μₗ_associativity G A.obj A'.obj m.obj
    μₗ_unitality := by
      intro m
      apply P.hom_ext
      change (λₗ[C] (m.obj ⊙ₗ n.obj)).hom =
        (αₗ (𝟙_ C) m.obj n.obj).inv ≫ ((λ_ m.obj).hom ⊙ₗₘ 𝟙 n.obj)
      rw [actionHom_id]
      exact μₗ_unitality G m.obj }
  letI (A : D.FullSubcategory) (m : L.FullSubcategory) : IsIso (μₗ F A m) :=
    (P.isoMk (X := F.obj (A ⊙ₗ m)) (Y := A ⊙ₗ F.obj m) (αₗ A.obj m.obj n.obj)).isIso_inv
  exact ModuleInternalHom.leftLinearOfIsIso F

def slices : (B).LeftSlices D.FullSubcategory where
  leftLinear := linearSlice D L N P act
  left_naturality A m {_ _} g := by
    apply P.hom_ext
    change A.obj ⊴ₗ (𝟙 m.obj ⊙ₗₘ g.hom) ≫ (αₗ _ _ _).inv =
      (αₗ _ _ _).inv ≫ (𝟙 (A.obj ⊗ m.obj) ⊙ₗₘ g.hom)
    simp
  balance_left A m d n := by
    apply P.hom_ext
    change (αₗ A.obj (m.obj ⊗ d.obj) n.obj).inv ≫ ((α_ _ _ _).inv ⊙ₗₘ 𝟙 n.obj) ≫
      (αₗ (A.obj ⊗ m.obj) d.obj n.obj).hom =
      A.obj ⊴ₗ (αₗ m.obj d.obj n.obj).hom ≫ (αₗ A.obj m.obj (d.obj ⊙ₗ n.obj)).inv
    rw [actionHom_id]
    apply (cancel_epi (αₗ A.obj (m.obj ⊗ d.obj) n.obj).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_mono (αₗ A.obj m.obj (d.obj ⊙ₗ n.obj)).hom).mp
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_epi ((α_ A.obj m.obj d.obj).hom ⊵ₗ n.obj)).mp
    rw [hom_inv_actionHomLeft_assoc, associator_actionHom]

end CatLib.SubcategoryAction
