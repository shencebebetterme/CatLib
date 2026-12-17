/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:13:35 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BraidedTensorProduct
public import CatLib.FusionCategory.Center.Abelian

/-! # Pairing central objects over a commutative ring

For linear monoidal categories `C,D`, the exterior product sends a pair of
central objects to a central object of the linear tensor product. Its crossing
with `(U,V)` is `c(U) ⊗ₜ d(V)`. The construction precedes additive completion
and does not require finite dimensionality or semisimplicity.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
namespace CatLib.LinearTensorProduct
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type*) [CommRing R] {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [MonoidalLinear R C] [MonoidalLinear R D]
local notation "L" => LinearTensorProduct R C D

/-- The componentwise half-braiding extends from pure arrows by additivity. -/
def pairHalf (X : Center C) (Y : Center D) : HalfBraiding (⟨X.1,Y.1⟩ : L) where
  β U := pureIso (X.2.β U.left) (Y.2.β U.right)
  naturality {U V} f := by
    induction f using hom_induction with
    | tmul a b =>
      change (((𝟙 X.1 ⊗ₘ a) ≫ (X.2.β V.left).hom) ⊗ₜ[R]
        ((𝟙 Y.1 ⊗ₘ b) ≫ (Y.2.β V.right).hom)) = _
      simp only [id_tensorHom, HalfBraiding.naturality, ← tensorHom_id]
      rfl
    | add _ _ i j =>
      simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add, i, j]
  monoidal U V := by
    change (X.2.β (U.left ⊗ V.left)).hom ⊗ₜ[R] (Y.2.β (U.right ⊗ V.right)).hom = _
    simp only [HalfBraiding.monoidal, ← id_tensorHom, ← tensorHom_id]
    rfl

/-- The exterior product on Drinfeld centers. -/
def centerExterior (C D : Type*) [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear R C] [MonoidalLinear R D] :
    Center C × Center D ⥤ Center (LinearTensorProduct R C D) where
  obj X := ⟨_,pairHalf R X.1 X.2⟩
  map {X Y} f := ⟨f.1.f ⊗ₜ[R] f.2.f, fun U => by
    change (((f.1.f ⊗ₘ 𝟙 U.left) ≫ (Y.1.2.β U.left).hom) ⊗ₜ[R]
      ((f.2.f ⊗ₘ 𝟙 U.right) ≫ (Y.2.2.β U.right).hom)) = _
    simp only [tensorHom_id, Center.Hom.comm, ← id_tensorHom]
    rfl⟩
  map_id _ := Center.ext _ _ rfl
  map_comp _ _ := Center.ext _ _ rfl

local notation "F" => centerExterior R C D
local notation "E" => exterior R C D

/-- The central structure on the pair of units is the standard one. -/
def centerExteriorUnit : 𝟙_ (Center L) ≅ (F).obj (𝟙_ (Center C × Center D)) := by
  let f : 𝟙_ (Center L) ⟶ (F).obj (𝟙_ (Center C × Center D)) :=
    ⟨𝟙 _, fun U => by
      rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl⟩
  letI : IsIso f.f := inferInstanceAs (IsIso (𝟙 (𝟙_ L)))
  exact Center.isoMk f

/-- The comparison of the tensor products is identity on the underlying pair. -/
def centerExteriorTensor (X Y : Center C × Center D) :
    (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) := by
  let f : (F).obj X ⊗ (F).obj Y ⟶ (F).obj (X ⊗ Y) :=
    ⟨𝟙 _, fun U => by
      rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      change ((Center.tensorObj X.1 Y.1).2.β U.left).hom ⊗ₜ[R]
        ((Center.tensorObj X.2 Y.2).2.β U.right).hom = _
      simp only [Center.tensorObj_snd_β, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
        whiskerRightIso_hom, ← tensorHom_id, ← id_tensorHom]
      rfl⟩
  letI : IsIso f.f := inferInstanceAs (IsIso (𝟙 (((F).obj X).1 ⊗ ((F).obj Y).1)))
  exact Center.isoMk f

instance : (F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := centerExteriorUnit R
  μIso := centerExteriorTensor R
  μIso_hom_natural_left := fun {A B} f Y => Center.ext _ _
    (μ_natural_left (E) (X := (A.1.1,A.2.1)) (Y := (B.1.1,B.2.1)) (f.1.f,f.2.f) (Y.1.1,Y.2.1))
  μIso_hom_natural_right := fun {A B} X f => Center.ext _ _
    (μ_natural_right (E) (X := (A.1.1,A.2.1)) (Y := (B.1.1,B.2.1)) (X.1.1,X.2.1) (f.1.f,f.2.f))
  associativity := fun X Y Z => Center.ext _ _
    (Functor.LaxMonoidal.associativity (E) (X.1.1,X.2.1) (Y.1.1,Y.2.1) (Z.1.1,Z.2.1))
  left_unitality := fun X => Center.ext _ _ (Functor.LaxMonoidal.left_unitality (E) (X.1.1,X.2.1))
  right_unitality := fun X => Center.ext _ _ (Functor.LaxMonoidal.right_unitality (E) (X.1.1,X.2.1)) }

instance : (F).Braided where
  braided X Y := by
    apply Center.ext
    change 𝟙 _ ≫ (β_ ((F).obj X) ((F).obj Y)).hom.f =
      (β_ ((F).obj X) ((F).obj Y)).hom.f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end CatLib.LinearTensorProduct
