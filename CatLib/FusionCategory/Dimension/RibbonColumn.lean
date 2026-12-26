/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:54:59 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalAmbient
public import CatLib.Modular.NormalizedRibbon

/-! # Dimension-weighted Hopf links over a fusion subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedFusionTrace
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  (r : RibbonStructure C) [Fintype (SimpleClass C)]

variable (B : ClosedSimpleClasses k C)
local notation "d" => ribbonSimpleDimensionOver k r

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem squaredNorm_ribbon_simple (j : SimpleClass C) :
    squaredNormOfIso k (r.toBraidingTwist.toPivotal.iso.app j.rep) = d j ^ 2 := by
  let p := r.toBraidingTwist.toPivotal
  apply (squaredNorm_of_balanced k (s := p.iso.app j.rep) ?_).trans
  · rfl
  · exact (r.isSpherical j.rep).trans (congrArg leftQuantumTrace
      (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) j.rep))

/-- Spherical dimensions square to the squared norms entering the
categorical dimension of any full fusion subcategory. -/
theorem ribbon_subcategory_dimension :
    B.categoricalDim = ∑ j : SimpleClass C, if B.mem j then d j ^ 2 else 0 := by
  let p := r.toBraidingTwist.toPivotal
  rw [B.categoricalDim_eq_sum (fun j => p.iso.app j.rep), ← Finset.sum_filter,
    Finset.sum_subtype _ (by simp : ∀ j, j ∈ Finset.univ.filter B.mem ↔ B.mem j)]
  exact Finset.sum_congr rfl fun j _ => squaredNorm_ribbon_simple (k := k) r j.val

/-- The S-transform of the regular object of a subcategory is supported
on its centralizer. The dimensions here are categorical dimensions. -/
theorem ribbon_subcategory_sum (i : SimpleClass C) :
    (∑ j : SimpleClass C, if B.mem j then d j * r.sMatrix k i j else 0) =
      if B.centralizer.mem i then (∑ j : SimpleClass C, if B.mem j then d j ^ 2 else 0) * d i else 0 := by
  let p := r.toBraidingTwist.toPivotal
  have link (j : SimpleClass C) : r.sMatrix k i j = d j * d i * normalizedS k p.iso j.rep i.rep := by
    rw [r.sMatrix_comm k i j]
    change quantumDimension k ((doubleBraiding j.rep i.rep).hom ≫ p.iso.hom.app (j.rep ⊗ i.rep)) = _
    rw [p.tensor]
    have dim (l : SimpleClass C) : rightDim k p.iso l.rep = d l := rfl
    simpa only [dim, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Category.assoc] using
      tensorComparison_link_trace k p.iso j.rep i.rep
  rw [← ribbon_subcategory_dimension r B, ← Finset.sum_filter, ← zero_mul (d i), ← ite_mul, ← B.weightedColumn_eq_ite p.iso,
    Finset.sum_subtype _ (by simp : ∀ j, j ∈ Finset.univ.filter B.mem ↔ B.mem j),
    ClosedSimpleClasses.weightedColumn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [squaredNorm_ribbon_simple (k := k) r,link]
  ring

end CatLib.FusionCenter
