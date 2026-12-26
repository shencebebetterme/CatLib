/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:12:23 +08:00
-/
module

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

/-- The intrinsic dimension `∑ i, |i|²` evaluated using any chosen
double-dual comparisons for simple representatives. -/
def intrinsicDim : k := by
  letI := SimpleClass.fintype k C
  exact categoricalDimOfIso k (simpleDoubleDualIso (C := C) k)

theorem intrinsicDim_eq (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    intrinsicDim k C = categoricalDimOfIso k s := by
  let := SimpleClass.fintype k C
  exact categoricalDimOfIso_independent k _ s

end FusionCategory
end CatLib
