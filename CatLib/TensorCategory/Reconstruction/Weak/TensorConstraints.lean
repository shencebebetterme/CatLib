/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:18:03 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.TensorSplitting

/-! # The usual associator and unit constraints on the split tensor products

After the two inclusions into the ordinary threefold tensor products, the
associator is the vector-space associator. The unit constraints similarly
contract the unit fiber against the oplax counit. Thus the transported
constraints agree with the split model, without choosing bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k)
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)] [F.Faithful]

attribute [local instance] monoidalCategory
local notation "E" => equivalence k F
local notation "R" => FiniteModuleRep k (End F)
local notation "G" => Equivalence.inverse (equivalence k F)

omit [MonoidalCategory C] in
theorem fiberIso_comparison (X : C) :
    (fiberIso k F ((comparison k F).obj X)).hom = F.map ((E).unitIso.app X).inv := by
  apply (cancel_epi (F.map ((E).unitIso.app X).hom)).mp
  rw [unit_fiberIso, ← F.map_comp, Iso.hom_inv_id, F.map_id]

variable [F.OplaxMonoidal]
open Functor.OplaxMonoidal

/-- Splitting first the outer and then the inner product on the left. -/
theorem split_left (M N P : R) :
    split k F (M ⊗ N) P ≫ split k F M N ▷ P.V =
    F.map (((E).unitIso.app ((G).obj M ⊗ (G).obj N)).inv ▷ (G).obj P) ≫
      δ F ((G).obj M ⊗ (G).obj N) ((G).obj P) ≫
      δ F ((G).obj M) ((G).obj N) ▷ F.obj ((G).obj P) ≫
      (((fiberIso k F M).hom ⊗ₘ (fiberIso k F N).hom) ⊗ₘ (fiberIso k F P).hom) := by
  erw [split, split, fiberIso_comparison k F ((G).obj M ⊗ (G).obj N), ← δ_natural_left_assoc]
  simp only [comp_whiskerRight, Category.assoc, tensorHom_comp_whiskerRight,
    tensorHom_comp_whiskerRight_assoc, whiskerRight_comp_tensorHom]
  rfl

/-- Splitting first the outer and then the inner product on the right. -/
theorem split_right (M N P : R) :
    split k F M (N ⊗ P) ≫ M.V ◁ split k F N P =
    F.map ((G).obj M ◁ ((E).unitIso.app ((G).obj N ⊗ (G).obj P)).inv) ≫
      δ F ((G).obj M) ((G).obj N ⊗ (G).obj P) ≫
      F.obj ((G).obj M) ◁ δ F ((G).obj N) ((G).obj P) ≫
      ((fiberIso k F M).hom ⊗ₘ ((fiberIso k F N).hom ⊗ₘ (fiberIso k F P).hom)) := by
  erw [split, split, fiberIso_comparison k F ((G).obj N ⊗ (G).obj P), ← δ_natural_right_assoc]
  simp only [whiskerLeft_comp, Category.assoc, tensorHom_comp_whiskerLeft,
    tensorHom_comp_whiskerLeft_assoc, whiskerLeft_comp_tensorHom]
  rfl

/-- The associator is the restriction of the ordinary associator. -/
theorem split_associator (M N P : R) :
    split k F (M ⊗ N) P ≫ split k F M N ▷ P.V ≫ (α_ M.V N.V P.V).hom =
      (α_ M N P).hom.hom ≫ split k F M (N ⊗ P) ≫ M.V ◁ split k F N P := by
  rw [← Category.assoc, split_left, split_right]
  change _ = F.map ((((E).unitIso.app ((G).obj M ⊗ (G).obj N)).inv ▷ (G).obj P) ≫
    (α_ ((G).obj M) ((G).obj N) ((G).obj P)).hom ≫
    (G).obj M ◁ ((E).unitIso.app ((G).obj N ⊗ (G).obj P)).hom) ≫ _
  simp only [Category.assoc, F.map_comp, associator_naturality,
    Functor.OplaxMonoidal.associativity_assoc]
  rw [← F.map_comp_assoc ((G).obj M ◁ _), ← whiskerLeft_comp,
    Iso.hom_inv_id, whiskerLeft_id, F.map_id, Category.id_comp]

/-- The left unit map contracts the first factor of the image. -/
theorem split_leftUnitor (M : R) :
    split k F (𝟙_ R) M ≫ η F ▷ M.V ≫ (λ_ M.V).hom = (λ_ M).hom.hom := by
  change _ = F.map ((((E).unitIso.app (𝟙_ C)).inv ▷ (G).obj M) ≫ (λ_ ((G).obj M)).hom) ≫
    (fiberIso k F M).hom
  rw [split]
  erw [fiberIso_comparison k F (𝟙_ C)]
  rw [tensorHom_def, Category.assoc, Category.assoc,
    whisker_exchange_assoc, leftUnitor_naturality, F.map_comp, Category.assoc,
    ← Functor.OplaxMonoidal.left_unitality_hom_assoc]
  exact δ_natural_left_assoc F ((E).unitIso.app (𝟙_ C)).inv ((G).obj M) _

/-- The right unit map contracts the second factor of the image. -/
theorem split_rightUnitor (M : R) :
    split k F M (𝟙_ R) ≫ M.V ◁ η F ≫ (ρ_ M.V).hom = (ρ_ M).hom.hom := by
  change _ = F.map (((G).obj M ◁ ((E).unitIso.app (𝟙_ C)).inv) ≫ (ρ_ ((G).obj M)).hom) ≫
    (fiberIso k F M).hom
  rw [split]
  erw [fiberIso_comparison k F (𝟙_ C)]
  rw [tensorHom_def', Category.assoc, Category.assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality, F.map_comp, Category.assoc,
    ← Functor.OplaxMonoidal.right_unitality_hom_assoc]
  exact δ_natural_right_assoc F ((G).obj M) ((E).unitIso.app (𝟙_ C)).inv _

end CatLib.FiberEnd.Weak
