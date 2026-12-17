/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:11:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaEvaluation

/-! # Tensor product on a diagonal block (EGNO 7.17.5)

The tensor product and associator are inherited from the ambient category.
The unit is the selected summand `U` of the original unit. Its inclusion
is inserted before applying each ambient unit constraint. The triangle
then follows from naturality of the ambient associator in its middle slot.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section Support
variable {C : Type*} [Category* C] [MonoidalCategory C] {U V : C}
    (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

/-- The left support of the first factor and the right support of the
second factor are inherited by the product. -/
theorem tensor_mem_block {X Y : C} (hx : IsIso (u.i ▷ X)) (hy : column v Y) :
    block u v (X ⊗ Y) := by
  refine ⟨?_, columnClosed v X Y hy⟩
  rw [show u.i ▷ (X ⊗ Y) =
    (α_ U X Y).inv ≫ u.i ▷ X ▷ Y ≫ (α_ (𝟙_ C) X Y).hom by simp]
  infer_instance

/-- A product of composable block objects, with the ambient tensor as carrier. -/
def blockTensor {W : C} {w : Retract W (𝟙_ C)} (X : Block u w) (Y : Block w v) :
    Block u v := ⟨X.obj ⊗ Y.obj, tensor_mem_block u v X.property.1 Y.property.2⟩

end Support

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U : C} (u : Retract U (𝟙_ C))
local notation "B" => Block u u
local notation "P" => block u u

/-- The canonical monoidal structure of a diagonal block. The tensor unit
is `U`, and both unit constraints use its inclusion into the ambient unit. -/
@[instance_reducible] def diagonalMonoidal : MonoidalCategory B where
  tensorObj := blockTensor u u
  whiskerLeft X _ _ f := (P).homMk (X.obj ◁ f.hom)
  whiskerRight f Y := (P).homMk (f.hom ▷ Y.obj)
  tensorHom f g := (P).homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨U, unit_row k u, (columnUnit k u).property⟩
  associator X Y Z := (P).isoMk (α_ X.obj Y.obj Z.obj)
  leftUnitor X := (P).isoMk (rowIso u u X)
  rightUnitor X := (P).isoMk (columnIso u ⟨X.obj, X.property.2⟩)
  tensorHom_def f g := (P).hom_ext (tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := (P).hom_ext (id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f g h l := (P).hom_ext
    (tensorHom_comp_tensorHom f.hom g.hom h.hom l.hom)
  whiskerLeft_id X Y := (P).hom_ext (whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := (P).hom_ext (id_whiskerRight X.obj Y.obj)
  associator_naturality f g h := (P).hom_ext (associator_naturality f.hom g.hom h.hom)
  leftUnitor_naturality {X Y} f := by
    apply (P).hom_ext
    change U ◁ f.hom ≫ u.i ▷ Y.obj ≫ (λ_ Y.obj).hom =
      (u.i ▷ X.obj ≫ (λ_ X.obj).hom) ≫ f.hom
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  rightUnitor_naturality {X Y} f := by
    apply (P).hom_ext
    change f.hom ▷ U ≫ Y.obj ◁ u.i ≫ (ρ_ Y.obj).hom =
      (X.obj ◁ u.i ≫ (ρ_ X.obj).hom) ≫ f.hom
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  pentagon W X Y Z := (P).hom_ext (pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := by
    apply (P).hom_ext
    change (α_ X.obj U Y.obj).hom ≫ X.obj ◁ (u.i ▷ Y.obj ≫ (λ_ Y.obj).hom) =
      (X.obj ◁ u.i ≫ (ρ_ X.obj).hom) ▷ Y.obj
    rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle, comp_whiskerRight]

/-- Additivity of the block tensor is inherited on underlying morphisms. -/
theorem diagonalMonoidalPreadditive :
    letI := diagonalMonoidal k u
    MonoidalPreadditive B := by
  let := diagonalMonoidal k u
  exact {
    whiskerLeft_zero := (P).hom_ext MonoidalPreadditive.whiskerLeft_zero
    zero_whiskerRight := (P).hom_ext MonoidalPreadditive.zero_whiskerRight
    whiskerLeft_add f g := (P).hom_ext (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
    add_whiskerRight f g := (P).hom_ext (MonoidalPreadditive.add_whiskerRight f.hom g.hom) }

/-- Both variables of the diagonal tensor product are linear over `k`. -/
theorem diagonalMonoidalLinear :
    letI := diagonalMonoidal k u
    letI := diagonalMonoidalPreadditive k u
    MonoidalLinear k B := by
  let := diagonalMonoidal k u
  let := diagonalMonoidalPreadditive k u
  exact {
    whiskerLeft_smul X _ _ r f := (P).hom_ext (MonoidalLinear.whiskerLeft_smul X.obj r f.hom)
    smul_whiskerRight r _ _ f X := (P).hom_ext (MonoidalLinear.smul_whiskerRight r f.hom X.obj) }

end CatLib.BlockMorita
