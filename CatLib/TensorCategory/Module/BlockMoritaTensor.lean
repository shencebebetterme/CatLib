/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:12:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaComposition
public import CatLib.TensorCategory.Module.BlockMoritaProduct
public import CatLib.TensorCategory.Module.BlockMoritaUnit
public import CatLib.TensorCategory.Module.BlockMoritaDualTensor

/-! # Right translation as a tensor equivalence on a diagonal block (EGNO 7.17.5)

The tensor product here is the original ambient tensor product. Its unit
is the chosen summand `U`. Right translations compose in diagrammatic order,
and their tensorator is the original associator of the multitensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U : C} (u : Retract U (𝟙_ C))

local notation "R" => RightExactModuleFunctor C (Column u) (Column u) k
local notation "T" => Equivalence.inverse (blockEquivalence k u u)

/-- The tensorator for right translations by objects of a diagonal block. -/
def translationTensorIso (X Y : Block u u) :
    letI := diagonalMonoidal k u
    (T).obj X ⊗ (T).obj Y ≅ (T).obj (X ⊗ Y) := by
  letI := diagonalMonoidal k u
  exact translationComposition k u u u X Y (X ⊗ Y).property

/-- The comparison is monoidal for the ambient product on the block. -/
@[instance_reducible] def translationMonoidal :
    letI := diagonalMonoidal k u
    (T).Monoidal := by
  letI := diagonalMonoidal k u
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := translationUnitIso k u
    μIso := translationTensorIso k u
    μIso_hom_natural_left := by
      intro X Y f Z
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change (((T).map f).hom.hom.app m).hom ▷ Z.obj ≫ (α_ m.obj Y.obj Z.obj).hom =
        (α_ m.obj X.obj Z.obj).hom ≫ (((T).map (f ▷ Z)).hom.hom.app m).hom
      rw [blockEquivalence_inverse_map, blockEquivalence_inverse_map]
      exact associator_naturality_middle m.obj f.hom Z.obj
    μIso_hom_natural_right := by
      intro X Y Z f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      let n := ((T).obj Z).obj.toFunctor.obj m
      change (((T).map f).hom.hom.app n).hom ≫ (α_ m.obj Z.obj Y.obj).hom =
        (α_ m.obj Z.obj X.obj).hom ≫ (((T).map (Z ◁ f)).hom.hom.app m).hom
      rw [blockEquivalence_inverse_map, blockEquivalence_inverse_map]
      exact associator_naturality_right m.obj Z.obj f.hom
    associativity := by
      intro X Y Z
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change (α_ m.obj X.obj Y.obj).hom ▷ Z.obj ≫ (α_ m.obj (X.obj ⊗ Y.obj) Z.obj).hom ≫
          (((T).map (α_ X Y Z).hom).hom.hom.app m).hom =
        𝟙 _ ≫ (α_ (m.obj ⊗ X.obj) Y.obj Z.obj).hom ≫
          (α_ m.obj X.obj (Y.obj ⊗ Z.obj)).hom
      rw [blockEquivalence_inverse_map, Category.id_comp]
      exact pentagon m.obj X.obj Y.obj Z.obj
    left_unitality := by
      intro X
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ = (columnIso u m).inv ▷ X.obj ≫ (α_ m.obj U X.obj).hom ≫
        (((T).map (λ_ X).hom).hom.hom.app m).hom
      rw [blockEquivalence_inverse_map]
      change 𝟙 _ = (columnIso u m).inv ▷ X.obj ≫ (α_ m.obj U X.obj).hom ≫
        m.obj ◁ (u.i ▷ X.obj ≫ (λ_ X.obj).hom)
      rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle,
        ← comp_whiskerRight, ← columnIso_hom, ← comp_whiskerRight, Iso.inv_hom_id,
        id_whiskerRight]
    right_unitality := by
      intro X
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      let n := ((T).obj X).obj.toFunctor.obj m
      change 𝟙 _ = (columnIso u n).inv ≫ (α_ m.obj X.obj U).hom ≫
        (((T).map (ρ_ X).hom).hom.hom.app m).hom
      rw [blockEquivalence_inverse_map]
      change 𝟙 _ = (columnIso u n).inv ≫ (α_ m.obj X.obj U).hom ≫
        m.obj ◁ (X.obj ◁ u.i ≫ (ρ_ X.obj).hom)
      rw [whiskerLeft_comp, ← associator_naturality_right_assoc, ← rightUnitor_tensor_hom]
      exact (columnIso u n).inv_hom_id.symm }

/-- The diagonal block is the reversed dual of its column. -/
def diagonalEquivalence : Block u u ≌ (DualModuleCategory C (Column u) k)ᴹᵒᵖ :=
  (blockEquivalence k u u).symm.trans (mopMopEquivalence R).symm

/-- Right multiplication intertwines the given tensor products. -/
@[instance_reducible] def diagonalEquivalenceMonoidal :
    letI := diagonalMonoidal k u
    (diagonalEquivalence k u).functor.Monoidal := by
  letI := diagonalMonoidal k u
  letI := translationMonoidal k u
  exact inferInstanceAs ((T) ⋙ (mopMopEquivalence R).inverse).Monoidal

/-- The comparison respects the original addition and scalar action on
morphisms of the full subcategory. -/
theorem diagonalEquivalenceLinear :
    letI := columnLinear k u
    (diagonalEquivalence k u).functor.Linear k := by
  let := columnLinear k u
  let : (mopMopEquivalence R).inverse.Linear k := { map_smul _ _ := rfl }
  exact inferInstanceAs (((T) ⋙ (mopMopEquivalence R).inverse).Linear k)

variable [Simple U] [IsAlgClosed k]

/-- The diagonal block is a finite tensor category, with the original
tensor product and the chosen simple summand of the unit. -/
@[instance_reducible] def blockFiniteTensor : FiniteTensorCategory k (Block u u) := by
  let := columnLinear k u
  let := diagonalTensor k u
  letI : RigidCategory (DualModuleCategory C (Column u) k)ᴹᵒᵖ := (diagonalTensor k u).rigid
  let := diagonalMonoidal k u
  let e := diagonalEquivalence k u
  let : e.functor.Linear k := diagonalEquivalenceLinear k u
  let : e.functor.Monoidal := diagonalEquivalenceMonoidal k u
  let : HasFiniteProducts (Block u u) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := abelianOfEquivalence e.functor
  let := rigidCategoryOfEquivalence e.toAdjunction
  let := FiniteAbelianCategory.ofLinearEquivalence k e
  let := diagonalMonoidalPreadditive k u
  let := diagonalMonoidalLinear k u
  let : IsMultitensorCategory k (Block u u) := {}
  let : IsTensorCategory k (Block u u) := by
    refine { unit_scalars := ?_ }
    have bij := split_of_isAlgClosed C k U
    constructor
    · intro a b hab
      exact bij.injective (End.ext (congrArg (fun f : End (𝟙_ (Block u u)) => f.asHom.hom) hab))
    · intro f
      obtain ⟨a, ha⟩ := bij.surjective (End.of f.asHom.hom)
      exact ⟨a, End.ext ((block u u).hom_ext (congrArg End.asHom ha))⟩
  exact FiniteTensorCategory.ofExisting k _

end CatLib.BlockMorita
