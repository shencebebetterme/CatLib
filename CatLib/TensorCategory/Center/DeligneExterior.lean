/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:24:31 +08:00
-/
module

public import CatLib.TensorCategory.Center.DeligneRestriction
public import CatLib.CategoryTheory.Monoidal.BraidedProduct

/-! # The exterior product of two central objects (EGNO 8.6.3)

Given a monoidal presentation of the Deligne product, the underlying object of
the exterior product is unchanged. Its half-braiding on exterior tests is the
pair of the two original half-braidings, transported by the tensorator.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open RelativeHalfBraiding
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] productBraiding

universe u v

section Pair
variable (C D : Type*) [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Match the two crossings componentwise in the cartesian product. -/
def centerPair : Center C × Center D ⥤ Center (C × D) where
  obj Z := ⟨(Z.1.1, Z.2.1), {
    β U := (Z.1.2.β U.1).prod (Z.2.2.β U.2)
    naturality := fun {_ _} f ↦ Prod.ext (Z.1.2.naturality f.1) (Z.2.2.naturality f.2)
    monoidal U V := Prod.ext (Z.1.2.monoidal U.1 V.1) (Z.2.2.monoidal U.2 V.2) }⟩
  map f := ⟨(f.1.f, f.2.f), fun U ↦ Prod.ext (f.1.comm U.1) (f.2.comm U.2)⟩

instance : (centerPair C D).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun _ _ ↦ Iso.refl _
  μIso_hom_natural_left := fun f Y ↦ Center.ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  μIso_hom_natural_right := fun X f ↦ Center.ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity := fun X Y Z ↦ by
    apply Center.ext
    change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := fun X ↦ by
    apply Center.ext
    change (λ_ _).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  right_unitality := fun X ↦ by
    apply Center.ext
    change (ρ_ _).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp }

end Pair

variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalCategory P] [MonoidalPreadditive P] [MultiringCategory k P]
    (T : DeligneTensorProduct.{v,u} k C D P) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj
local notation "E" => T.extendCenter

/-- The extended center unit is the central tensor unit. -/
def extendCenterUnit : 𝟙_ (Center P) ≅ (E).obj (𝟙_ _) :=
  Center.isoMk ⟨𝟙 _, T.comm_of_exterior (X := 𝟙_ (Center P)) (Y := (E).obj (𝟙_ _))
    (𝟙 _) (fun U ↦ by
      change 𝟙 _ ▷ (J).obj U ≫ (T.deligneCrossing _).hom.app ((J).obj U) =
        ((𝟙_ (Center P)).2.β ((J).obj U)).hom ≫ (J).obj U ◁ 𝟙 _
      rw [deligneCrossing_app]
      simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl)⟩

/-- Extension preserves tensor products by the uniqueness of their crossings. -/
def extendCenterTensor (Z W : RelativeCenter (J)) :
    (E).obj Z ⊗ (E).obj W ≅ (E).obj (Z ⊗ W) :=
  Center.isoMk ⟨𝟙 _, T.comm_of_exterior (X := (E).obj Z ⊗ (E).obj W)
    (Y := (E).obj (Z ⊗ W)) (𝟙 _) (fun U ↦ by
      change 𝟙 _ ▷ (J).obj U ≫ (T.deligneCrossing _).hom.app ((J).obj U) =
        (crossProduct ((T.deligneCrossing Z.2).app _) ((T.deligneCrossing W.2).app _)).hom ≫
          (J).obj U ◁ 𝟙 _
      simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
        deligneCrossing_app]
      change (crossProduct (Z.2.β U) (W.2.β U)).hom = _
      simp only [crossProduct, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.symm_hom, Iso.app_hom, deligneCrossing_app])⟩

instance : (E).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := T.extendCenterUnit
  μIso := T.extendCenterTensor
  μIso_hom_natural_left := fun f Z ↦ Center.ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  μIso_hom_natural_right := fun Z f ↦ Center.ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity := fun X Y Z ↦ by
    apply Center.ext
    change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ X.1 Y.1 Z.1).hom = (α_ X.1 Y.1 Z.1).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := fun X ↦ by
    apply Center.ext
    change (λ_ X.1).hom = 𝟙 _ ▷ X.1 ≫ 𝟙 _ ≫ (λ_ X.1).hom
    simp
  right_unitality := fun X ↦ by
    apply Center.ext
    change (ρ_ X.1).hom = X.1 ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.1).hom
    simp }

/-- The exterior functor on Drinfeld centers, computed on the underlying
objects by the given exterior functor. -/
abbrev centerExterior : Center C × Center D ⥤ Center P :=
  centerPair C D ⋙ RelativeCenter.push (J) ⋙ T.extendCenter

/-- The crossing on an exterior test object in terms of the two input
half-braidings. -/
theorem centerExterior_crossing (Z : Center C × Center D) (U : C × D) :
    ((T.centerExterior.obj Z).2.β ((J).obj U)).hom =
      μ (J) (Z.1.1, Z.2.1) U ≫ (J).map ((Z.1.2.β U.1).hom ×ₘ (Z.2.2.β U.2).hom) ≫
        δ (J) U (Z.1.1, Z.2.1) :=
  T.deligneCrossing_app (ofTensorFunctor (J) ((centerPair C D).obj Z)) U

/-- On underlying objects the tensorator is the original one. -/
theorem centerExterior_tensorator (Z W : Center C × Center D) :
    (μ T.centerExterior Z W).f = μ (J) (Z.1.1, Z.2.1) (W.1.1, W.2.1) := by
  change (𝟙 _ ≫ μ (J) (Z.1.1, Z.2.1) (W.1.1, W.2.1)) ≫ (J).map (𝟙 _) = _
  rw [Category.id_comp, (J).map_id, Category.comp_id]

instance : T.centerExterior.Braided where
  braided Z W := by
    apply Center.ext
    change (μ T.centerExterior Z W).f ≫ (J).map
      ((Z.1.2.β W.1.1).hom ×ₘ (Z.2.2.β W.2.1).hom) =
      ((T.centerExterior.obj Z).2.β ((J).obj (W.1.1, W.2.1))).hom ≫ (μ T.centerExterior W Z).f
    rw [centerExterior_tensorator, centerExterior_tensorator, centerExterior_crossing,
      Category.assoc, Category.assoc, δ_μ]
    erw [Category.comp_id]

end CatLib.DeligneTensorProduct
