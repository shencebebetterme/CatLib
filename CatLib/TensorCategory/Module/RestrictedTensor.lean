module

public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Tensor actions on full subcategories

Let `D ⊆ C` be monoidal. Full subcategories closed under `D ⊗ -` and `- ⊗ D`
are bimodule categories over `D`. When `M ⊗ N ⊆ P`, the associator of `C`
balances multiplication `M × N ⥤ P` over `D`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
namespace CatLib.RestrictedTensor
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (D M : ObjectProperty C) [D.IsMonoidal]

/-- Closure under tensoring with objects of `D` on the left. -/
class LeftStable : Prop where
  tensor {X Y : C} : D X → M Y → M (X ⊗ Y)

/-- Closure under tensoring with objects of `D` on the right. -/
class RightStable : Prop where
  tensor {X Y : C} : M X → D Y → M (X ⊗ Y)

open MonoidalLeftAction in
instance leftAction [LeftStable D M] :
    MonoidalLeftAction D.FullSubcategory M.FullSubcategory where
  actionObj X m := ⟨X.obj ⊗ m.obj, LeftStable.tensor (D := D) X.property m.property⟩
  actionHomLeft f m := M.homMk (f.hom ▷ m.obj)
  actionHomRight X {_ _} f := M.homMk (X.obj ◁ f.hom)
  actionHom f g := M.homMk (f.hom ⊗ₘ g.hom)
  actionAssocIso X Y m := M.isoMk (α_ X.obj Y.obj m.obj)
  actionUnitIso m := M.isoMk (λ_ m.obj)
  actionHom_def f g := M.hom_ext (actionHom_def f.hom g.hom)
  actionHomRight_id X m := M.hom_ext (actionHomRight_id X.obj m.obj)
  id_actionHomLeft X m := M.hom_ext (id_actionHomLeft X.obj m.obj)
  actionHom_comp f g p q := M.hom_ext (actionHom_comp f.hom g.hom p.hom q.hom)
  actionAssocIso_hom_naturality f g h := M.hom_ext (actionAssocIso_hom_naturality f.hom g.hom h.hom)
  actionUnitIso_hom_naturality f := M.hom_ext (actionUnitIso_hom_naturality (C := C) f.hom)
  whiskerLeft_actionHomLeft X {_ _} f m := M.hom_ext (whiskerLeft_actionHomLeft X.obj f.hom m.obj)
  whiskerRight_actionHomLeft X f m := M.hom_ext (whiskerRight_actionHomLeft X.obj f.hom m.obj)
  associator_actionHom X Y Z m := M.hom_ext (associator_actionHom X.obj Y.obj Z.obj m.obj)
  leftUnitor_actionHom X m := M.hom_ext (leftUnitor_actionHom X.obj m.obj)
  rightUnitor_actionHom X m := M.hom_ext (rightUnitor_actionHom X.obj m.obj)

open MonoidalRightAction in
instance rightAction [RightStable D M] :
    MonoidalRightAction D.FullSubcategory M.FullSubcategory where
  actionObj m X := ⟨m.obj ⊗ X.obj, RightStable.tensor (D := D) m.property X.property⟩
  actionHomLeft f X := M.homMk (f.hom ▷ X.obj)
  actionHomRight m {_ _} f := M.homMk (m.obj ◁ f.hom)
  actionHom f g := M.homMk (f.hom ⊗ₘ g.hom)
  actionAssocIso m X Y := M.isoMk (α_ m.obj X.obj Y.obj).symm
  actionUnitIso m := M.isoMk (ρ_ m.obj)
  actionHom_def f g := M.hom_ext (actionHom_def f.hom g.hom)
  actionHomRight_id X m := M.hom_ext (actionHomRight_id X.obj m.obj)
  id_actionHomLeft X m := M.hom_ext (id_actionHomLeft X.obj m.obj)
  actionHom_comp f g p q := M.hom_ext (actionHom_comp f.hom g.hom p.hom q.hom)
  actionAssocIso_hom_naturality f g h := M.hom_ext (actionAssocIso_hom_naturality f.hom g.hom h.hom)
  actionUnitIso_hom_naturality f := M.hom_ext (actionUnitIso_hom_naturality (C := C) f.hom)
  actionHomRight_whiskerRight f X m := M.hom_ext (actionHomRight_whiskerRight f.hom X.obj m.obj)
  whiskerRight_actionHomLeft X {_ _} f m := M.hom_ext (whiskerRight_actionHomLeft X.obj f.hom m.obj)
  actionHom_associator X Y Z m := M.hom_ext (actionHom_associator X.obj Y.obj Z.obj m.obj)
  actionHom_leftUnitor X m := M.hom_ext (actionHom_leftUnitor X.obj m.obj)
  actionHom_rightUnitor X m := M.hom_ext (actionHom_rightUnitor X.obj m.obj)

open MonoidalRightAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-- Right translation by `Y` commutes with the left action via the inverse associator. -/
@[instance_reducible] def translation [LeftStable D M] [RightStable D M] (Y : D.FullSubcategory) :
    (actionRight M.FullSubcategory Y).LeftLinear D.FullSubcategory where
  μₗ X m := M.homMk (α_ X.obj m.obj Y.obj).inv
  δₗ X m := M.homMk (δₗ (actionRight C Y.obj) X.obj m.obj)
  μₗ_naturality_left f m := M.hom_ext (μₗ_naturality_left (actionRight C Y.obj) f.hom m.obj)
  μₗ_naturality_right X {_ _} f := M.hom_ext (μₗ_naturality_right (actionRight C Y.obj) X.obj f.hom)
  μₗ_associativity X Z m := M.hom_ext (μₗ_associativity (actionRight C Y.obj) X.obj Z.obj m.obj)
  μₗ_unitality m := M.hom_ext (μₗ_unitality (C := C) (actionRight C Y.obj) m.obj)
  δₗ_naturality_left f m := M.hom_ext (δₗ_naturality_left (actionRight C Y.obj) f.hom m.obj)
  δₗ_naturality_right X {_ _} f := M.hom_ext (δₗ_naturality_right (actionRight C Y.obj) X.obj f.hom)
  δₗ_associativity X Z m := M.hom_ext (δₗ_associativity (actionRight C Y.obj) X.obj Z.obj m.obj)
  δₗ_unitality_inv m := M.hom_ext (δₗ_unitality_inv (C := C) (actionRight C Y.obj) m.obj)
  μₗ_comp_δₗ X m := M.hom_ext (Functor.LeftLinear.μₗ_comp_δₗ (actionRight C Y.obj) X.obj m.obj)
  δₗ_comp_μₗ X m := M.hom_ext (Functor.LeftLinear.δₗ_comp_μₗ (actionRight C Y.obj) X.obj m.obj)

instance bimodule [LeftStable D M] [RightStable D M] :
    BimoduleCategory D.FullSubcategory D.FullSubcategory M.FullSubcategory where
  translation := translation D M
  naturality g X m := M.hom_ext (BimoduleCategory.regular.naturality g.hom X.obj m.obj)
  tensor X m Y Z := M.hom_ext (BimoduleCategory.regular.tensor X.obj m.obj Y.obj Z.obj)
  unit X m := M.hom_ext (BimoduleCategory.regular.unit X.obj m.obj)

variable (N P : ObjectProperty C) [RightStable D M] [LeftStable D N]
  (mul : ∀ {X Y}, M X → N Y → P (X ⊗ Y))

/-- The ambient associator gives `B(m ⊗ X,n) ≅ B(m,X ⊗ n)`. -/
def balanced : BalancedBifunctor D.FullSubcategory M.FullSubcategory N.FullSubcategory
    P.FullSubcategory where
  toFunctor := {
    obj z := ⟨z.1.obj ⊗ z.2.obj, mul z.1.property z.2.property⟩
    map f := P.homMk (f.1.hom ⊗ₘ f.2.hom)
    map_id z := P.hom_ext (MonoidalCategory.id_tensorHom_id z.1.obj z.2.obj)
    map_comp f g := P.hom_ext (tensorHom_comp_tensorHom f.1.hom f.2.hom g.1.hom g.2.hom).symm }
  balance m x n := P.isoMk (α_ m.obj x.obj n.obj)
  naturality f g h := P.hom_ext (associator_naturality f.hom g.hom h.hom)
  associativity m x y n := P.hom_ext
    ((BalancedBifunctor.regularTensor C C).associativity m.obj x.obj y.obj n.obj)
  unit m n := P.hom_ext ((BalancedBifunctor.regularTensor C C).unit m.obj n.obj)

open Functor.LaxRightLinear Functor.OplaxRightLinear

variable [LeftStable D M] [RightStable D N] [LeftStable D P] [RightStable D P]

@[instance_reducible] def sliceLeft (n : N.FullSubcategory) :
  ((balanced D M N P mul).first n).LeftLinear D.FullSubcategory := by
  let S := (BalancedBifunctor.regularTensor C C).first n.obj
  letI : S.LeftLinear C := (BimoduleTensorProduct.regularOuter (C := C)).leftLinear n.obj
  exact {
    μₗ X m := P.homMk (μₗ S X.obj m.obj)
    μₗ_naturality_left {_ _} f m := P.hom_ext (μₗ_naturality_left (C := C) S f.hom m.obj)
    μₗ_naturality_right X {_ _} f := P.hom_ext (μₗ_naturality_right (C := C) S X.obj f.hom)
    μₗ_associativity X Y m := P.hom_ext (μₗ_associativity (C := C) S X.obj Y.obj m.obj)
    μₗ_unitality m := P.hom_ext (μₗ_unitality (C := C) S m.obj)
    δₗ X m := P.homMk (δₗ S X.obj m.obj)
    δₗ_naturality_left {_ _} f m := P.hom_ext (δₗ_naturality_left (C := C) S f.hom m.obj)
    δₗ_naturality_right X {_ _} f := P.hom_ext (δₗ_naturality_right (C := C) S X.obj f.hom)
    δₗ_associativity X Y m := P.hom_ext (δₗ_associativity (C := C) S X.obj Y.obj m.obj)
    δₗ_unitality_inv m := P.hom_ext (δₗ_unitality_inv (C := C) S m.obj)
    μₗ_comp_δₗ X m := P.hom_ext (Functor.LeftLinear.μₗ_comp_δₗ S X.obj m.obj)
    δₗ_comp_μₗ X m := P.hom_ext (Functor.LeftLinear.δₗ_comp_μₗ S X.obj m.obj) }

@[instance_reducible] def sliceRight (m : M.FullSubcategory) :
  ((balanced D M N P mul).second m).RightLinear D.FullSubcategory := by
  let S := (BalancedBifunctor.regularTensor C C).second m.obj
  letI : S.RightLinear C := (BimoduleTensorProduct.regularOuter (C := C)).rightLinear m.obj
  exact {
    μᵣ m X := P.homMk (μᵣ S m.obj X.obj)
    μᵣ_naturality_left {_ _} f m := P.hom_ext (μᵣ_naturality_left (C := C) S f.hom m.obj)
    μᵣ_naturality_right X {_ _} f := P.hom_ext (μᵣ_naturality_right (C := C) S X.obj f.hom)
    μᵣ_associativity m X Y := P.hom_ext (μᵣ_associativity (C := C) S m.obj X.obj Y.obj)
    μᵣ_unitality m := P.hom_ext (μᵣ_unitality (C := C) S m.obj)
    δᵣ m X := P.homMk (δᵣ S m.obj X.obj)
    δᵣ_naturality_left {_ _} f m := P.hom_ext (δᵣ_naturality_left (C := C) S f.hom m.obj)
    δᵣ_naturality_right X {_ _} f := P.hom_ext (δᵣ_naturality_right (C := C) S X.obj f.hom)
    δᵣ_associativity m X Y := P.hom_ext (δᵣ_associativity (C := C) S m.obj X.obj Y.obj)
    δᵣ_unitality_inv m := P.hom_ext (δᵣ_unitality_inv (C := C) S m.obj)
    μᵣ_comp_δᵣ m X := P.hom_ext (Functor.RightLinear.μᵣ_comp_δᵣ S m.obj X.obj)
    δᵣ_comp_μᵣ m X := P.hom_ext (Functor.RightLinear.δᵣ_comp_μᵣ S m.obj X.obj) }

/-- Multiplication intertwines the two outer actions. The comparison maps are
the corresponding associators in the ambient monoidal category. -/
def outer : (balanced D M N P mul).OuterActions D.FullSubcategory D.FullSubcategory where
  leftLinear := sliceLeft D M N P mul
  rightLinear := sliceRight D M N P mul
  left_naturality X m {_ _} g := P.hom_ext
    ((BimoduleTensorProduct.regularOuter (C := C)).left_naturality X.obj m.obj g.hom)
  right_naturality f n Y := P.hom_ext
    ((BimoduleTensorProduct.regularOuter (C := C)).right_naturality f.hom n.obj Y.obj)
  interchange X m n Y := P.hom_ext
    ((BimoduleTensorProduct.regularOuter (C := C)).interchange X.obj m.obj n.obj Y.obj)
  balance_left X m d n := P.hom_ext
    ((BimoduleTensorProduct.regularOuter (C := C)).balance_left X.obj m.obj d.obj n.obj)
  balance_right m d n Y := P.hom_ext
    ((BimoduleTensorProduct.regularOuter (C := C)).balance_right m.obj d.obj n.obj Y.obj)

end CatLib.RestrictedTensor
