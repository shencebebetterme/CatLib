/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:52:23 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.PointedRibbon
public import CatLib.Modular.HopfLinkCharacters

/-! # Recognizing pointed modular categories from twists

In a ribbon fusion category with group-like simple labels of dimension
one, the balancing equation recovers the full Hopf pairing from the twists.
This applies to any realization of the labels.
-/

@[expose] public section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory
open scoped Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C]
  {G : Type*} [CommGroup G] [Fintype G]
  (r : RibbonStructure C) (e : G ≃ SimpleClass C) (Q : PreMetricForm k G)
  (hmul : ∀ x y, Nonempty ((e x).rep ⊗ (e y).rep ≅ (e (x * y)).rep))
  (hd : ∀ x, ribbonSimpleDimensionOver k r (e x) = 1)
  (ht : ∀ x, twistScalar k r (e x) = (Q.q x : k))

include hmul hd ht

/-- In pointed labels the Hopf pairing is the polarization of the twists. -/
theorem sMatrix_eq_of_pointed_labels :
    (r.sMatrix k).submatrix e e = Matrix.of Q.pointedS := by
  let := Fintype.ofEquiv G e
  ext x y
  have h (l : SimpleClass C) :
      fusionMultiplicity k (e x).rep (e y).rep l.rep = if l = e (x * y) then 1 else 0 := by
    rw [fusionMultiplicity, (Linear.homCongr k (Iso.refl l.rep) (hmul x y).some).finrank_eq,
      finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep, SimpleClass.of_rep]
  rw [Matrix.submatrix_apply, Matrix.of_apply]
  apply mul_left_cancel₀ (mul_ne_zero (show twistScalar k r (e x) ≠ 0 by
    rw [ht]; exact (Q.q x).ne_zero) (show twistScalar k r (e y) ≠ 0 by
    rw [ht]; exact (Q.q y).ne_zero))
  rw [sMatrix_balancing_sum_over]
  simp only [h, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ribbonTrace_id_eq_ribbonSimpleDimensionOver,
    hd, mul_one, ht]
  change _ = _ * ((Q.q (x*y) / (Q.q x * Q.q y) : kˣ) : k)
  rw [Units.val_div_eq_div_val, Units.val_mul, mul_div_cancel₀ _ (mul_ne_zero
    (Q.q x).ne_zero (Q.q y).ne_zero)]

/-- Group-like lines with a metric twist form give a modular category. -/
theorem modular_of_metric_labels (h : Q.IsMetric) : r.IsModular k := by
  rw [r.isModular_iff_det_submatrix_ne_zero k e, sMatrix_eq_of_pointed_labels r e Q hmul hd ht]
  exact h.det_ne_zero

end CatLib.FusionCenter
