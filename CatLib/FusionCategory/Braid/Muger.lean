/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:43:55 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Deligne
public import CatLib.FusionCategory.MugerDecomposition

/-! # Braid multiplicities for mutually centralizing sectors -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Frobenius Frobenius.DiskMap
attribute [local instance] fusionCategory productBraiding Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- A nondegenerate fusion subcategory and its Müger centralizer give a
diagonal tensor decomposition for every multiplicity representation. -/
def braidMultiplicityEquiv (nd : IsMugerNondegenerate S.Category)
    (nz : TensorCategory.globalDim k S.Category ≠ 0)
    (X A : S.Category) (Y B : S.centralizer.Category) (n : ℕ) :
    (diagonalAction k X A Y B n).Equiv
      (braidMultiplicityAction k (X.obj ⊗ Y.obj) (A.obj ⊗ B.obj) n) := by
  letI := S.multiplicationBraided
  exact exteriorEquiv S.multiplication X A Y B n (S.multiplication_factorization nd nz).1

end CatLib.ClosedSimpleClasses
