/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:52:26 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivariantization.Lifts
public import CatLib.CategoryTheory.CStarSubcategory

/-! # The category of unitary equivariant objects

An adjoint still intertwines the transported unitary action maps.
The underlying faithful functor thus induces a C*-norm with the given
dagger and the original tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.UnitaryLifts
open CategoryTheory MonoidalCategory CategoricalGroupAction DaggerCategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G C : Type*} [Group G] [Category* C] [UnitaryFusionCategory C]
  [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] (L : UnitaryLifts G C)

/-- Unitary equivariant objects for the specified lifts. -/
abbrev Category := L.objects.FullSubcategory

/-- Underlying object of the original unitary fusion category. -/
abbrev underlying : L.Category ⥤ C := L.objects.ι ⋙ forget G C

theorem adjoint_comm {X Y : L.Category} (f : X ⟶ Y) (g : G) :
    (Y.obj.u g).hom ≫ dagger f.hom.hom =
      (act C g).map (dagger f.hom.hom) ≫ (X.obj.u g).hom := by
  apply (L.comm_iff _ _).mpr
  have h := congrArg dagger (L.naturality f.hom g)
  rw [dagger_comp,dagger_comp,← (L.unitary g).map,
    (X.property g).dagger_hom,(Y.property g).dagger_hom] at h
  apply (cancel_mono (L.atObject X.obj g).inv).mp
  rw [Category.assoc,h,Iso.hom_inv_id_assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]

instance : DaggerCategory L.Category where
  dagger f := ObjectProperty.homMk ⟨dagger f.hom.hom,L.adjoint_comm f⟩
  dagger_id X := L.underlying.map_injective (DaggerCategory.dagger_id X.obj.obj)
  dagger_comp f g := L.underlying.map_injective (DaggerCategory.dagger_comp f.hom.hom g.hom.hom)
  dagger_dagger f := L.underlying.map_injective (DaggerCategory.dagger_dagger f.hom.hom)

@[simp] theorem dagger_hom {X Y : L.Category} (f : X ⟶ Y) :
    (dagger f).hom.hom = dagger f.hom.hom := rfl

instance : CStarCategory L.Category := by
  let (X Y : L.Category) : FiniteDimensional ℂ (X ⟶ Y) :=
    FiniteDimensional.of_injective (L.underlying.mapLinearMap ℂ) L.underlying.map_injective
  exact CStarCategory.ofFaithful L.underlying (fun _ => rfl)

instance : UnitaryMonoidalCategory L.Category where
  tensor_dagger f g := L.underlying.map_injective
    (UnitaryMonoidalCategory.tensor_dagger f.hom.hom g.hom.hom)
  associator_unitary X Y Z := L.underlying.map_injective
    (UnitaryMonoidalCategory.associator_unitary X.obj.obj Y.obj.obj Z.obj.obj)
  leftUnitor_unitary X := L.underlying.map_injective
    (UnitaryMonoidalCategory.leftUnitor_unitary X.obj.obj)
  rightUnitor_unitary X := L.underlying.map_injective
    (UnitaryMonoidalCategory.rightUnitor_unitary X.obj.obj)

/-- The faithful tensor functor retains the original dagger. -/
theorem underlying_unitary : Unitary.IsUnitary L.underlying := by
  refine ⟨fun _ => rfl,?_,fun X Y => ?_⟩
  · change dagger (𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ 𝟙 _
    simp
  · change dagger (𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ 𝟙 _
    simp

end CatLib.EquivariantObject.UnitaryLifts
