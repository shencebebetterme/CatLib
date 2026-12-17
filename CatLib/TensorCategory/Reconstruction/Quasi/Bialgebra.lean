/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:32:55 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Coassoc
public import CatLib.TensorCategory.Reconstruction.Quasi.Normalization
public import CatLib.TensorCategory.Reconstruction.Quasi.Pentagon

/-! # Reconstruction from a normalized quasi-fiber functor (EGNO 5.12.4)

The tensor comparison need not commute with the associators. Its failure to
commute is measured by the unit Φ of (5.20). The pentagon comes from C,
and normalization is used only for the counit and the triangle.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

/-- The quasi-bialgebra on End F, with the four identities (5.21)–(5.24). -/
def quasiBialgebra (hJ : J.IsNormalized) : QuasiBialgebra k (End F) where
  delta := quasiComul k F J
  counit := quasiCounit k F J
  associator := quasiAssociator k F J
  quasi_coassoc := quasi_coassoc k F J
  pentagon := quasiAssociator_pentagon k F J
  counit_left := quasiCounit_left k F J hJ
  counit_right := quasiCounit_right k F J hJ
  normalized := quasiAssociator_normalized k F J hJ

include J in
theorem quasiEnd_finiteDimensional : FiniteDimensional k (End F) := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact finiteDimensional k F

end CatLib.FiberEnd
