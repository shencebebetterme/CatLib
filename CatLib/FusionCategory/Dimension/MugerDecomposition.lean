/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:22:55 +08:00
-/
module

public import CatLib.FusionCategory.MugerDecomposition
public import CatLib.FusionCategory.Dimension.ExteriorProduct
public import CatLib.FusionCategory.Dimension.MugerCentralizer
public import CatLib.TensorCategory.Crossed.NeutralCenter

/-! # Centralizer dimension and double centralization for a nondegenerate subcategory

The intersection with the centralizer detects nondegeneracy. In this case
the factors generate the category, their dimensions multiply and the
centralizer has the same transparent objects as the ambient category.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib.ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
section
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open TensorCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

/-- A nondegenerate factor and its centralizer contribute multiplicatively
to intrinsic global dimension. -/
theorem intrinsicDim_mul_centralizer (S : ClosedSimpleClasses k C)
    (nd : IsMugerNondegenerate S.Category) :
    globalDim k C = globalDim k S.Category * globalDim k S.centralizer.Category :=
  (S.multiplication_factorization nd).1.globalDim_eq_mul

end

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
  (nd : IsMugerNondegenerate S.Category)
local notation "Sub" => ClosedSimpleClasses k C
attribute [local instance] Abelian.hasFiniteBiproducts

include nd

omit [Fintype (SimpleClass C)] in
/-- The ranks of a nondegenerate factor and its centralizer multiply to
the ambient rank, independently of a ribbon structure. -/
theorem rank_mul_centralizer_of_nondegenerate :
    Nat.card (SimpleClass S.Category) * Nat.card (SimpleClass S.centralizer.Category) =
      Nat.card (SimpleClass C) := by
  let := SimpleClass.fintype k C
  rw [← Nat.card_prod]
  exact Nat.card_congr (S.multiplicationEquiv nd)

/-- A nondegenerate fusion subcategory and its centralizer generate the ambient category. -/
theorem sup_centralizer_of_nondegenerate : S ⊔ S.centralizer = ⊤ := by
  rw [S.sup_centralizer_eq_centralizer_inf,S.nondegenerate_iff_inf_centralizer.mp nd]
  exact top_unique ((le_centralizer_iff ..).mpr (trivial_le _))

/-- A nondegenerate fusion subcategory times its centralizer has the FP dimension of the ambient category. -/
theorem fpDim_mul_centralizer_of_nondegenerate :
    S.fpDim * S.centralizer.fpDim = fusionGlobalFPDim (C := C) k := by
  rw [S.fpDim_mul_eq_sup_mul_inf, S.sup_centralizer_of_nondegenerate nd,
    S.nondegenerate_iff_inf_centralizer.mp nd, fpDim_top, fpDim_trivial, mul_one]

/-- The transparent simples of the complementary factor are exactly the
transparent simples of the ambient category, as ambient labels. -/
theorem centralizer_inf_doubleCentralizer :
    S.centralizer ⊓ S.centralizer.centralizer = (⊤ : Sub).centralizer := by
  rw [← S.sup_centralizer_of_nondegenerate nd, centralizer_sup]

omit nd [Fintype (SimpleClass C)] in
/-- The double centralizer formula for the nondegenerate factor. -/
theorem doubleCentralizer_of_nondegenerate (_nd : IsMugerNondegenerate S.Category) :
    S.centralizer.centralizer = S ⊔ (⊤ : Sub).centralizer :=
  S.doubleCentralizer

end CatLib.ClosedSimpleClasses
