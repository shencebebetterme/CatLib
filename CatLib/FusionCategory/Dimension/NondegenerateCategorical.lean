/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:31:17 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalUnit
public import CatLib.FusionCategory.Center.PivotalDimensionSquare

/-! # Complementary categorical dimensions of centralizers

Müger, *On the structure of modular categories*, Theorem 3.2. This is
the categorical dimension formula, including ribbons with signed dimensions.
-/

@[expose] public section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (A : ClosedSimpleClasses k C)

/-- In a nondegenerate braided fusion category, `dim(A) * dim(A′) = dim(C)`
for the intrinsic dimension defined by squared norms of simples. -/
theorem categoricalDim_mul_centralizer_of_ambient_nondegenerate (nd : IsMugerNondegenerate C) :
    A.categoricalDim * A.centralizer.categoricalDim = (⊤ : ClosedSimpleClasses k C).categoricalDim := by
  classical
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  rw [A.categoricalDim_mul_centralizer, (isMugerNondegenerate_iff_centralizer_top k).mp nd,
    inf_eq_right.mpr (trivial_le A), categoricalDim_trivial, mul_one]

/-- With any spherical pivot, the complementary dimension is computed by
`dim(A) * dim(A′) = ∑ i, dim(i)^2`, even when individual dimensions have signs. -/
theorem categoricalDim_mul_centralizer_spherical [Fintype (SimpleClass C)]
    (nd : IsMugerNondegenerate C) (p : PivotalStructure C) (hs : p.IsSpherical) :
    A.categoricalDim * A.centralizer.categoricalDim =
      ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
  rw [A.categoricalDim_mul_centralizer_of_ambient_nondegenerate nd,
    categoricalDim_top (fun i => p.iso.app i.rep), categoricalDimOfIso_eq_pivotal_sum k p]
  exact Finset.sum_congr rfl fun i _ => (congrArg (pivotalDimension k p i.rep * ·)
    (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm)).trans (sq _).symm

end CatLib.ClosedSimpleClasses
