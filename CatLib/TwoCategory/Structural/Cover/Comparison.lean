/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:31:43 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Unit
public import CatLib.TwoCategory.Structural.Cover.Connectivity
public import CatLib.TwoCategory.Structural.Cover.Klein
public import CatLib.TwoCategory.Structural.Dimension.Pointed
public import CatLib.TwoCategory.Connected

/-! # Full support, reconstruction and dimensions for graded presentations

For a Gray fusion target of a free construction out of graded 2-vector
spaces, we test the unit comparison on the ranks of the underlying
graded object of the unit. Independently, we compute the dimension of
the actual stabilizer block attached to a trivializing cover.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

universe u w v t
variable {G k : Type u} [Group G] [Field k] [IsAlgClosed k] [CharZero k]

section Comparison
variable [Finite G] {D : Type t} [Bicategory.{w,max v w} D] [Strict D]
    [∀ X Y : D, Abelian (X ⟶ Y)] [∀ X Y : D, Linear k (X ⟶ Y)]
    {M : Gray.MonoidStructure D} (h : Gray.IsFusion k M)
    (F : GradedTwoVect k G → D) (U : Pseudofunctor D (GradedTwoVect k G))
    (adj : ∀ X Y, (F X ⟶ Y) ≌ (X ⟶ U.obj Y))
    (unit : ∀ X, SimpleObject X → Simple ((adj X (F X)).functor.obj (𝟙 (F X))))
    [∀ Y : D, (U.mapFunctor Y Y).Faithful]

omit [Group G] in
include h unit in
/-- The unit comparison detects all components precisely when the
underlying object of the tensor unit sees every degree. -/
theorem comparison_iff :
    letI := h.finite
    IsBiequivalence (Comparison.pseudofunctor M.unit k) ↔
      ∀ g, 0 < (U.obj M.unit).rank g := by
  let := h.finite
  let := h.simple
  rw [h.reconstruction_iff, connected_iff F U adj unit k GradedTwoVect.hasFiniteSums
    (GradedTwoVect.hasSimpleDecompositions k G) M.unit, GradedTwoVect.generates_iff]

variable {π : G → G → G → G → kˣ} (R : Resolution π)

/-- For a realization of a cover it suffices to identify the underlying
unit up to graded equivalence. No completion of 2Vect is assumed. -/
def Resolution.compare (e : Bicategory.Equivalence R.graded (U.obj M.unit)) :
    letI := h.braidedLoops
    Biequivalence D (ModCat.{w,max v w} k (EndMonoidal M.unit)) := by
  let := h.finite
  apply h.reconstruction
  apply h.reconstruction_iff.mp
  apply (comparison_iff h F U adj unit).mpr
  rw [← (GradedTwoVect.equivalent_iff _ _).mp ⟨e⟩]
  exact (GradedTwoVect.generates_iff _).mp R.full_support
end Comparison

namespace Resolution
variable {π : G → G → G → G → kˣ} (R : Resolution π)

omit [IsAlgClosed k] [CharZero k] in
theorem pairs_size : Nat.card R.pairs = Nat.card G * Nat.card R.p.ker ^ 2 := by
  rw [R.diagonal.card_eq_card_quotient_mul_card_subgroup,
    ← Nat.card_congr R.kernelCosets, ← Nat.card_congr R.diagonalEquiv.toEquiv,
    ← Subgroup.card_ker_mul_card_of_surjective R.onto]
  ring

/-- Douglas–Reutter dimension of the stabilizer module bicategory. -/
theorem dimension_block :
    dimension k R.Block = ((Nat.card G : k) * (Nat.card R.p.ker : k) ^ 2)⁻¹ := by
  rw [ModCat.dimension_twisted R.ratio R.ratio_cocycle, R.pairs_size, Nat.cast_mul, Nat.cast_pow]

/-- The loop dimension at the simple diagonal module is the order of
the whole stabilizer, even for nonsplit covers. -/
theorem loop_dimension :
    letI := R.simple_base
    loopDim k R.base = Nat.card R.pairs := by
  let := R.simple_base
  exact inv_injective ((dimension_of_connected k R.Block R.connected R.base).symm.trans
    (ModCat.dimension_twisted R.ratio R.ratio_cocycle))

end Resolution

theorem BinaryCover.dimension_block :
    dimension ℂ BinaryCover.cover.Block = (1048576 : ℂ)⁻¹ := by
  rw [Resolution.dimension_block, BinaryCover.ker_size,
    show Nat.card Pointed.Klein = 4 by rw [Nat.card_eq_fintype_card]; decide]
  norm_num

end CatLib.TwoCategory.Structural
