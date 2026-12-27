/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:25:32 +08:00
-/
module

public import CatLib.TensorCategory.Center.MoritaInverse

/-! # The regular module and relative tensor products in the Picard group

The regular left module represents the identity. Its positive right translations
are equivalent as a bimodule action to the usual regular right translations.
For multiplication we choose a representative with its universal balanced functor
and both outer actions, using the product theorem for positive Morita classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory DualModuleCategory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C]
    [FiniteTensorCategory k C] [BraidedCategory C]

/-- The class of a module up to equivalence of left modules. -/
abbrev cls (M : PicardModule k C) : PicardClasses k C := Quotient.mk _ M

variable [IsAlgClosed k]

/-- A chosen Picard representative of the relative product. -/
def product (M N : PicardModule k C) : PicardModule k C :=
  (PicardClasses.exists_product M N).choose

/-- The balanced product of the underlying bimodules with positive right actions.
Its relative Deligne universal property includes natural transformations. -/
def productTensor (M N : PicardModule k C) :
    BimoduleTensorProduct.{v,max u v} k C C C M.morita.carrier N.morita.carrier
      (M.product N).morita.carrier :=
  (PicardClasses.exists_product M N).choose_spec.some

@[simp] theorem product_class (M N : PicardModule k C) :
    (M.product N).cls = M.cls * N.cls :=
  (PicardClasses.mul_of_product k C M N _ (M.productTensor N)).symm

section Regular
variable (k) (C : Type (max u v)) [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C]

local notation "R" => MoritaModule.regular k C
attribute [local instance] regularLinearModuleCategory

theorem regular_positive :
    of (R).transport ∈ trivialOn k (Center.ofBraided C) := by
  rw [of_eq_iff.mpr MoritaModule.regular_transport]
  exact (trivialOn k (Center.ofBraided C)).one_mem

/-- The tensor category itself with its regular left action. -/
def regular : PicardModule k C where
  carrier := C
  linearAction := regularLinearModuleCategory k
  exactAction := (R).exactAction
  indecomposable := (R).dual.indecomposable_of_finiteTensor (R).exactAction
  invertible := (inductions_iff k C C).mp
    (PositiveAction.positive_invertible (R).dual (regular_positive k C))

/-- Positive right translation on the regular module agrees with the regular
bimodule up to bimodule equivalence. -/
theorem regular_bimodule :
    Nonempty (BimoduleCategoryEquivalence C C (regular k C).morita.carrier (R).carrier) :=
  PositiveAction.bimodule_of_left (regular k C).morita.dual (R).dual
    (regular k C).exactAction (R).exactAction (regular k C).positive
    (regular_positive k C) (ModuleEquivalence.refl C C)

@[simp] theorem regular_class : (regular k C).cls = 1 := by
  apply PicardClasses.inclusion_injective k C
  rw [cls, PicardClasses.inclusion_mk, map_one, ← MoritaModule.regular_class k C]
  exact Quotient.sound (regular_bimodule k C)

end Regular

end CatLib.PicardModule
