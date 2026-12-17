/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:08:01 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.TensorSupport
public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.FusionTensorPowers
public import CatLib.CategoryTheory.Monoidal.SumOfUnits

/-! # Tensor Serre subcategories and simple support

In a semisimple category the simple constituents determine membership in
any full subcategory closed under subquotients and finite sums. In a fusion
category this identifies a tensor Serre subcategory with a closed set of
simple labels. See EGNO, *Tensor Categories*, §§4.11 and 4.14.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical ZeroObject
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
set_option backward.isDefEq.respectTransparency false

include k in
/-- Membership in a tensor subcategory is detected on `Hom(i,X) ≠ 0` for simple `i`. -/
theorem IsTensorSubcategory.iff_support {P : ObjectProperty C}
    (hp : IsTensorSubcategory P) (X : C) :
    P X ↔ simpleSupport {i : SimpleClass C | P i.rep} X := by
  exact hp.iff_support_of_semisimple (IsMultifusionCategory.semisimple (k := k) X)

include k in
/-- In a fusion category a tensor subcategory already satisfies the Serre axioms. -/
theorem IsTensorSubcategory.serre {P : ObjectProperty C} (hp : IsTensorSubcategory P) :
    P.IsSerreClass := by
  exact hp.serre_of_semisimple (IsMultifusionCategory.semisimple (k := k))

variable [IsAlgClosed k] [Fintype (SimpleClass C)]

/-- The full subcategory specified by a closed set of labels is closed under
all tensor, subquotient, sum and duality operations. -/
theorem ClosedSimpleClasses.isTensor (S : ClosedSimpleClasses k C) :
    IsTensorSubcategory S.property := by
  apply isTensorSubcategory_of_subquotients_tensor k
  · let := FusionCategory.simpleUnit (C := C) k
    exact ⟨𝟙_ C, S.property.prop_unit, fun h => id_nonzero _ (h.eq_of_src _ _)⟩
  · exact simpleSupport.biproduct S.mem
  · rintro X Y ⟨Z,i,p,hi,hp⟩ h
    exact S.property.prop_of_epi p (S.property.prop_of_mono i h)
  · exact fun hx hy => ObjectProperty.prop_tensor hx hy

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The trivial support consists exactly of sums `𝟙 ⊞ ⋯ ⊞ 𝟙`, including zero. -/
theorem simpleSupport_unit_iff (X : C) :
    simpleSupport {fusionUnitClass k} X ↔ IsSumOfTensorUnits X :=
  simpleSupport.single_unit_iff (fusionUnitClassRepIso k)
    (IsMultifusionCategory.semisimple (k := k) X)

end CatLib
