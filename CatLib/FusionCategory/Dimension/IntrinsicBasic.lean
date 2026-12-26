/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:12:23 +08:00
-/
module
public import CatLib.TensorCategory.GlobalDim

public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # Intrinsic global dimension of a fusion category

The sum of squared norms is independent of the comparisons with
the double dual.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace FusionCategory
universe v
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category.{v} C] [FusionCategory k C]

/-- Compute the intrinsic global dimension using any double-dual comparisons
on representatives. The formula is independent of all of these choices. -/
theorem intrinsicDim_eq (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    TensorCategory.globalDim k C = categoricalDimOfIso k s := by
  let := SimpleClass.fintype k C
  rw [globalDim_eq_sum_squaredNorm]
  unfold categoricalDimOfIso
  exact Finset.sum_congr rfl fun i _ => squaredNorm_eq_of_scalar k (s i)

end FusionCategory
end CatLib
