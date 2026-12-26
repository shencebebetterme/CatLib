/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:50:14 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RulesEquiv
public import CatLib.FusionCategory.CentralizerTest
public import CatLib.FusionCategory.MugerLattice
public import CatLib.Modular.NormalizedRibbonComparison

/-! # Fusion rules and centralizers from the S-matrix

Use only the vacuum row and invertibility on the source. The centralizer
test applies to a whole fusion subcategory, so positivity is unnecessary.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter BraidedFusionTrace Matrix
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  (r : RibbonStructure C) (s : RibbonStructure D)

/-- Match the labels of two ribbon fusion categories, the unit and the
unnormalized Hopf links. -/
structure SMatrixEquiv where
  labels : SimpleClass C ≃ SimpleClass D
  unit : labels (fusionUnitClass k) = fusionUnitClass k
  entry : ∀ i j, r.sMatrix k i j = s.sMatrix k (labels i) (labels j)

namespace SMatrixEquiv
variable {k r s} (e : SMatrixEquiv k r s)

omit [IsAlgClosed k] in
theorem dimension (i : SimpleClass C) :
    ribbonSimpleDimensionOver k r i = ribbonSimpleDimensionOver k s (e.labels i) := by
  rw [← sMatrix_vacuum_over,e.entry,e.unit,sMatrix_vacuum_over]

omit [IsAlgClosed k] in
theorem normalized (i j : SimpleClass C) :
    normalizedRibbonMatrix k r i j = normalizedRibbonMatrix k s (e.labels i) (e.labels j) := by
  simp only [normalizedRibbonMatrix,of_apply,e.entry,e.dimension]

omit [IsAlgClosed k] in
include e in
/-- Reindex both axes by the same bijection. This preserves the determinant. -/
theorem modular_iff : r.IsModular k ↔ s.IsModular k := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  have h : r.sMatrix k = (s.sMatrix k).submatrix e.labels e.labels :=
    Matrix.ext e.entry
  change (r.sMatrix k).det ≠ 0 ↔ (s.sMatrix k).det ≠ 0
  rw [h, Matrix.det_submatrix_equiv_self]

variable [CharZero k]

/-- Recover tensor multiplicities by solving the linear system with
the columns of S as basis. -/
def rules (hm : r.IsModular k) : FusionRulesEquiv k C D where
  labels := e.labels
  unit := e.unit
  multiplicity i j t := by
    let := SimpleClass.fintype k C
    let := SimpleClass.fintype k D
    let x (l : SimpleClass C) : k := fusionMultiplicity k i.rep j.rep l.rep
    let y (l : SimpleClass C) : k :=
      fusionMultiplicity k (e.labels i).rep (e.labels j).rep (e.labels l).rep
    suffices x = y from Nat.cast_injective (R := k) (congrFun this t)
    apply (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_sMatrix_over k r hm))
    funext a
    apply mul_right_cancel₀ (ribbonSimpleDimensionOver_ne_zero k r a)
    rw [mulVec,dotProduct,mulVec,dotProduct,Finset.sum_mul,Finset.sum_mul]
    calc
      _ = r.sMatrix k a i * r.sMatrix k a j := by
        rw [sMatrix_product_over]
        exact Finset.sum_congr rfl fun l _ => by rw [mul_comm _ (x l)]
      _ = _ := by
        rw [e.entry,e.entry,sMatrix_product_over,← e.labels.sum_comp]
        apply Finset.sum_congr rfl
        intro l _
        rw [e.entry,e.dimension,mul_comm _ (y l)]

theorem centralizer_test [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    (r : RibbonStructure C) (i : SimpleClass C) :
    S.centralizer.mem i ↔ ∀ j, S.mem j → normalizedRibbonMatrix k r j i = 1 := by
  let p := r.toBraidingTwist.toPivotal
  constructor
  · exact fun h j hj => normalizedRibbonMatrix_of_centralizes k r j i
      (h j.rep ((S.simple_rep j).mpr hj)).symm
  intro h
  have a : ∀ X : S.Category, Centralizes X.obj i.rep := by
    apply (S.centralizes_iff_normalizedS_eq_one p.iso i.rep).mpr
    intro j
    rw [normalizedS_eq_normalizedRibbonMatrix k p.iso r]
    exact h j.val j.property
  exact fun X hx => (a ⟨X,hx⟩).symm

/-- The induced correspondence of fusion subcategories commutes with
Müger centralizers. -/
theorem centralizer [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (hm : r.IsModular k) (T : ClosedSimpleClasses k D) :
    ((e.rules hm).pull T).centralizer = (e.rules hm).pull T.centralizer := by
  apply SetLike.ext
  intro i
  change ((e.rules hm).pull T).centralizer.mem i ↔ T.centralizer.mem (e.labels i)
  rw [centralizer_test _ r,centralizer_test _ s]
  constructor
  · intro h j hj
    obtain ⟨t,rfl⟩ := e.labels.surjective j
    rw [← e.normalized]
    exact h t hj
  · intro h j hj
    rw [e.normalized]
    exact h _ hj

end SMatrixEquiv
end CatLib
