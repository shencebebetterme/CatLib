/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:31:03 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepFrame
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties

/-! # The canonical representation subcategory is transparent

For a braided action, the crossing on a representation is determined by its
values on vectors. Each vector contributes the crossing with the tensor unit.
Both the ambient braiding and the specified half-braiding have this property.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.RepFrame
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u

variable {k G : Type u} [Field k] [Group G] {D : Type*} [Category* D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [BraidedCategory D]
  [CategoricalGroupAction G D] [MonoidalGroupAction G D] [IsBraidedGroupAction G D]


section Columns
variable {K : FDRep k G ⥤ Center (EquivariantObject G D)} [K.Monoidal] (a : RepFrame K)
include a

/-- The central structure of the represented copower agrees with the ambient braiding. -/
theorem ambient (V : FDRep k G) (X : EquivariantObject G D) :
    ((K.obj V).2.β X).hom = (β_ (K.obj V).1 X).hom := by
  apply Hom.ext
  apply a.hom_ext_right V X.obj
  intro v
  change a.ι V v ▷ X.obj ≫ (((K.obj V).2.β X).hom).hom =
    a.ι V v ▷ X.obj ≫ (β_ (K.obj V).1.obj X.obj).hom
  rw [a.central, braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]

/-- Objects of the canonical representation subcategory are transparent. -/
theorem transparent (V : FDRep k G) (X : EquivariantObject G D) : Centralizes X (K.obj V).1 := by
  apply Centralizes.symm
  rw [centralize_iff]
  apply Hom.ext
  apply a.hom_ext_right V X.obj
  intro v
  change a.ι V v ▷ X.obj ≫ (β_ (K.obj V).1.obj X.obj).hom ≫ (β_ X.obj (K.obj V).1.obj).hom =
    a.ι V v ▷ X.obj ≫ 𝟙 _
  rw [braiding_comp_naturality_left, braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

end Columns

/-- The inclusion of representations is braided even after forgetting the central structure. -/
@[instance_reducible] def underlyingBraided {K : FDRep k G ⥤ Center (EquivariantObject G D)}
    [K.Braided] (a : RepFrame K) : (K ⋙ Center.forget (EquivariantObject G D)).Braided where
  braided V W := by
    change (𝟙 _ ≫ (μ K V W).f) ≫ (K.map (β_ V W).hom).f =
      (β_ (K.obj V).1 (K.obj W).1).hom ≫ 𝟙 _ ≫ (μ K W V).f
    rw [Category.id_comp, Category.id_comp, ← a.ambient]
    exact congrArg (fun p : K.obj V ⊗ K.obj W ⟶ K.obj (W ⊗ V) => p.f)
      (Functor.LaxBraided.braided (F := K) V W)

end CatLib.EquivariantObject.RepFrame
