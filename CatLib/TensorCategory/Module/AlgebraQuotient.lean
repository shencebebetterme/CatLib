/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:39:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleAbelian
public import CatLib.CategoryTheory.Abelian.CoverPermutation
public import CatLib.TensorCategory.Module.DualLinearAction

/-! # Algebra quotients by two-sided ideals

A quotient of the regular bimodule inherits a unique product. The
left and right actions provide the two factorizations of multiplication
needed for descent. We only use exactness of tensoring, so this also
works in nonsemisimple categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Limits
open scoped MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] [RigidCategory C]

namespace AlgebraQuotient

local instance {X Y : C} (f : X ⟶ Y) [Epi f] (Z : C) : Epi (Z ◁ f) :=
  (tensorLeft Z).map_epi f

local instance {X Y : C} (f : X ⟶ Y) [Epi f] (Z : C) : Epi (f ▷ Z) :=
  (tensorRight Z).map_epi f

local instance {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  infer_instance

variable {A : Mon C} {Y : Bimod A A} (p : Bimod.regular A ⟶ Y) [Epi p.hom]

/-- The kernel of the quotient acts trivially, by right linearity. -/
theorem kernel_actLeft : kernel.ι p.hom ▷ Y.X ≫ Y.actLeft = 0 := by
  apply (cancel_epi (kernel p.hom ◁ p.hom)).mp
  have w : A.X ◁ p.hom ≫ Y.actLeft = p.hom ▷ A.X ≫ Y.actRight :=
    p.left_act_hom.symm.trans p.right_act_hom
  erw [whisker_exchange_assoc, w,
    ← comp_whiskerRight_assoc, kernel.condition]
  simp

/-- Descend the left action through the quotient on the first variable. -/
def mul : Y.X ⊗ Y.X ⟶ Y.X :=
  let h := isColimitCoforkMapOfIsColimit' (tensorRight Y.X) (kernel.condition p.hom)
    (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))
  h.desc (CokernelCofork.ofπ Y.actLeft (kernel_actLeft p))

@[reassoc]
theorem quotient_mul : p.hom ▷ Y.X ≫ mul p = Y.actLeft := by
  let h := isColimitCoforkMapOfIsColimit' (tensorRight Y.X) (kernel.condition p.hom)
    (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))
  exact h.fac (CokernelCofork.ofπ Y.actLeft (kernel_actLeft p)) WalkingParallelPair.one

@[reassoc]
theorem mul_hom : μ[A.X] ≫ p.hom = (p.hom ⊗ₘ p.hom) ≫ mul p := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, quotient_mul]
  exact p.left_act_hom

/-- Algebra structure on a two-sided quotient of the regular bimodule. -/
@[instance_reducible] def monObj : MonObj Y.X where
  one := η[A.X] ≫ p.hom
  mul := mul p
  one_mul := by
    apply (cancel_epi ((𝟙_ C) ◁ p.hom)).mp
    erw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
      ← MonoidalCategory.tensorHom_def'_assoc, ← mul_hom, ← Category.assoc,
      MonObj.one_mul, leftUnitor_naturality]
    rfl
  mul_one := by
    apply (cancel_epi (p.hom ▷ (𝟙_ C))).mp
    erw [whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
      ← MonoidalCategory.tensorHom_def_assoc, ← mul_hom, ← Category.assoc,
      MonObj.mul_one, rightUnitor_naturality]
    rfl
  mul_assoc := by
    apply (cancel_epi ((p.hom ⊗ₘ p.hom) ⊗ₘ p.hom)).mp
    erw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, ← mul_hom, Category.comp_id]
    have lhs : ((μ[A.X] ≫ p.hom) ⊗ₘ p.hom) = μ[A.X] ▷ A.X ≫ (p.hom ⊗ₘ p.hom) := by
      erw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have rhs : (p.hom ⊗ₘ (μ[A.X] ≫ p.hom)) = A.X ◁ μ[A.X] ≫ (p.hom ⊗ₘ p.hom) := by
      erw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    erw [lhs, Category.assoc, ← mul_hom, ← Category.assoc, MonObj.mul_assoc,
      associator_naturality_assoc, ← id_tensorHom Y.X (mul p), tensorHom_comp_tensorHom_assoc,
      Category.comp_id, ← mul_hom, rhs, Category.assoc (A.X ◁ μ[A.X]), ← mul_hom]
    simp only [Category.assoc]
    rfl

theorem isMonHom :
    letI := monObj p
    IsMonHom (show A.X ⟶ Y.X from p.hom) := by
  let := monObj p
  exact ⟨rfl, mul_hom p⟩

end AlgebraQuotient
end CatLib.Bimodule
