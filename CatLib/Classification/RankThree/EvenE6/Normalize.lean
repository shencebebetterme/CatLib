/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:11:44 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Solve
public import CatLib.FusionCategory.FusionMultiplicity.VacuumCriterion
public import CatLib.TensorCategory.Equivalence.Tensor

/-! # Normalizing a rigid even E₆ recoupling

Rigid duality ensures that the coefficient at the unit of the square
does not vanish, in every gauge. After the two initial basis changes,
the last pentagon supplies the nonzero off-diagonal entry that allows
the last scalar normalization.
-/

@[expose] public section
namespace CatLib.EvenE6
open CategoryTheory FusionMultiplicity Coordinates
set_option backward.isDefEq.respectTransparency false

variable (R : Solution) [RigidCategory R.Space]

theorem vacuum_ne : (coordinates R).M 0 0 ≠ 0 :=
  (R.vacuum_of_rigid (a := 2) (b := 2) (by decide) (vacuum_unique 2)).1.ne_zero

theorem gauge_vacuum_ne (u : Gauge) : (coordinates (u • R)).M 0 0 ≠ 0 := by
  obtain ⟨r⟩ := TensorCategory.nonempty_rigidCategory_of_equivalence
    (Rules.VertexGauge.equivalence u R) ⟨inferInstance⟩
  exact vacuum_ne (u • R)

/-- Three changes of trivalent bases, each inducing a tensor equivalence. -/
theorem exists_normal : ∃ u : Gauge, (coordinates (u • R)).Normal := by
  obtain ⟨a,h⟩ := Gauge.exists_base R
  obtain ⟨v,j,k,l⟩ := Gauge.exists_standard (a • R) h (gauge_vacuum_ne R a)
  have b : (coordinates ((v*a) • R)).Standard := by
    rw [mul_smul]
    exact ⟨j,k,l⟩
  let A := (v*a) • R
  have f := b.small (Coordinates.pentagon A) (M_unit A) (gauge_vacuum_ne R (v*a))
  let x := Units.mk0 _ (f.equations (Coordinates.pentagon A)).off_ne
  refine ⟨Gauge.residual x⁻¹ * (v*a),?_⟩
  rw [mul_smul]
  refine ⟨⟨Gauge.residual_base A x⁻¹ b.toBase, (Gauge.residual_A A x⁻¹).trans b.diagonal,
    (Gauge.residual_F A x⁻¹).trans b.flip⟩,?_⟩
  exact (Gauge.residual_entry A x⁻¹).trans x.inv_val

/-- The only parameters in a normalized recoupling are a square root of
minus one and a choice of the root of the vacuum quadratic. -/
theorem normal_form (h : (coordinates R).Normal) :
    (coordinates R).B 1 0 ^ 2 = -1 ∧ (2*(coordinates R).M 0 0 + 1)^2 = 3 ∧
    coordinates R = canonical ((coordinates R).B 1 0) ((coordinates R).M 0 0) := by
  have P := Coordinates.pentagon R
  have s := h.toStandard.small P (M_unit R) (vacuum_ne R)
  refine ⟨s.square P,?_,h.determined P (M_unit R) (vacuum_ne R)⟩
  linear_combination 2 * (s.equations P).vacuum_quad

end CatLib.EvenE6
