/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:51:19 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalCentralizer
public import CatLib.FusionCategory.GoodReduction.Dimension

/-! # Pseudo-unitarity of a fusion subcategory

Compute the intrinsic dimension of the full subcategory in the ambient
simple basis. Each term is the squared Frobenius–Perron dimension when
the ambient fusion category is pseudo-unitary.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem subcategory_categoricalDim (pu : IsPseudoUnitary C) (S : ClosedSimpleClasses ℂ C) :
    S.categoricalDim = (S.fpDim : ℂ) := by
  rw [S.categoricalDim_eq_sum (simpleDoubleDualIso ℂ),S.fpDim_eq_sum,
    Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter S.mem ↔ S.mem i),
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (squaredNorm_eq_fpDim_sq pu _).trans (Complex.ofReal_pow _ _).symm

/-- Pseudo-unitarity descends to every full fusion subcategory. -/
theorem pseudoUnitary (S : ClosedSimpleClasses ℂ C) (pu : IsPseudoUnitary C) :
    letI := S.fusionCategory
    IsPseudoUnitary S.Category := by
  let := S.fusionCategory
  let s := simpleDoubleDualIso (C := S.Category) ℂ
  exact ⟨s,(S.categoricalDim_eq_intrinsic s).symm.trans (S.subcategory_categoricalDim pu)⟩

end CatLib.ClosedSimpleClasses
