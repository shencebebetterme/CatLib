/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:31:08 +08:00
-/
module

public import CatLib.FusionRing.Pointed
public import CatLib.Modular.DatumBalancing
public import CatLib.GroupTheory.PreMetricForm

/-! # Recognizing pointed modular data

The vacuum row alone detects pointedness. Orthogonality evaluates the
central average of the unit at every column, so dimensions of square one
force every basis element to be invertible. On the recovered abelian
group the dimensions form a sign character. Dividing the actual twists
by this character gives a nondegenerate quadratic form.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I] (D : ModularDatum K I)

local notation "d" => D.S D.vacuum

/-- Dualizing the row of S is equivalent to dualizing the column. -/
theorem dual_entry (i j : I) : D.S (D.based.dual i) j = D.S i (D.based.dual j) := by
  have h := D.symmetric.inv.apply i j
  rw [D.inverseEntry_eq_dual, D.inverseEntry_eq_dual] at h
  rw [D.symmetric.apply (D.based.dual j) i]
  exact (div_left_inj' D.globalDimension_ne_zero).mp h

/-- Evaluating the central average at a column gives its formal codegree. -/
theorem centralAverage_one_column (j : I) :
    D.columnCharacter j (D.based.centralAverage 1) = (∑ a, d a ^ 2) / d j ^ 2 := by
  simp only [BasedRingData.centralAverage, mul_one, map_sum, map_mul, columnCharacter_basis,
    div_mul_div_comm, ← pow_two, ← Finset.sum_div]
  congr 1
  have orth := D.row_orthogonality j j
  rw [ite_eq_left rfl] at orth
  rw [← orth]
  exact Finset.sum_congr rfl fun i _ => by
    rw [D.dual_entry, D.symmetric.apply j i, D.symmetric.apply (D.based.dual j) i]

theorem columnCharacter_vacuum (i : I) :
    D.columnCharacter D.vacuum (D.based.basis i) = d i := by
  rw [columnCharacter_basis, D.dim_vacuum, div_one, D.symmetric.apply D.vacuum i]

/-- An abstract modular datum is pointed precisely when every simple
dimension squares to one. This does not presuppose a categorification. -/
theorem pointed_iff_dim_sq :
    D.based.IsPointed ↔ ∀ i, d i ^ 2 = 1 := by
  constructor
  · intro hp i
    have eq := congrArg (D.columnCharacter D.vacuum) (hp i)
    simpa only [map_mul, D.columnCharacter_vacuum, D.dim_dual, map_one, pow_two] using eq
  · intro h
    apply (D.based.isPointed_iff_centralAverage D.vacuum_basis).mpr
    apply Subtype.ext
    funext j
    change D.columnCharacter j (D.based.centralAverage 1) =
      D.columnCharacter j (Fintype.card I : D.rowRing)
    rw [D.centralAverage_one_column, map_natCast]
    simp [h]

section Labels
variable [CommGroup I]
    (hm : ∀ i j, D.based.basis (i * j) = D.based.basis i * D.based.basis j)

include hm in
theorem vacuum_eq_one : D.vacuum = 1 := by
  apply D.based.basis.injective
  simpa only [mul_one, D.vacuum_basis, one_mul] using hm D.vacuum 1

include hm in
theorem dual_eq_inv (i : I) : D.based.dual i = i⁻¹ := by
  have tau := D.based.tau_mul i⁻¹ i
  rw [← hm, inv_mul_cancel, ← D.vacuum_eq_one hm, D.based.tau_basis,
    ← D.vacuum_basis, Module.Basis.repr_self, Finsupp.single_eq_same] at tau
  by_contra hn
  simp [Ne.symm hn] at tau

include hm in
theorem dimension_mul (i j : I) : d (i*j) = d i * d j := by
  rw [← D.columnCharacter_vacuum, hm, map_mul, D.columnCharacter_vacuum,
    D.columnCharacter_vacuum]

/-- The vacuum row as a multiplicative character of the labels. -/
def dimensionSign : I →* Kˣ :=
  MonoidHom.mk' (fun i => Units.mk0 (d i) (D.dim_ne_zero i))
    (fun i j => Units.ext (D.dimension_mul hm i j))

theorem dimensionSign_apply (i : I) : (D.dimensionSign hm i : K) = d i := rfl

theorem dimensionSign_sq (i : I) : D.dimensionSign hm i ^ 2 = 1 := by
  have h : D.dimensionSign hm i⁻¹ = D.dimensionSign hm i := by
    apply Units.ext
    rw [← D.dual_eq_inv hm, dimensionSign_apply, dimensionSign_apply, D.dim_dual]
  rw [pow_two]
  rw [map_inv] at h
  exact (congrArg (· * D.dimensionSign hm i) h.symm).trans (inv_mul_cancel _)

include hm in
/-- The pointed balancing law, including possible negative dimensions. -/
theorem pointed_balancing (i j : I) :
    (↑(D.T i)⁻¹ : K) * ↑(D.T j)⁻¹ * D.S i j =
      (↑(D.T (i*j))⁻¹ : K) * (d i * d j) := by
  rw [D.balancing, ← D.dimension_mul hm]
  simp [PositiveBasis.coeff, ← hm, Finsupp.single_apply]

/-- The self-braiding determined by the twist and the dimension sign. -/
def pointedQuadratic (i : I) : Kˣ := D.dimensionSign hm i * (D.T i)⁻¹

theorem pointedQuadratic_inv (i : I) :
    D.pointedQuadratic hm i⁻¹ = D.pointedQuadratic hm i := by
  rw [← D.dual_eq_inv hm, pointedQuadratic, pointedQuadratic, D.T_dual]
  exact congrArg (· * _) (Units.ext (D.dim_dual i))

theorem polarization_eq (i j : I) :
    polarization (D.pointedQuadratic hm) i j =
      (D.T (i*j))⁻¹ / ((D.T i)⁻¹ * (D.T j)⁻¹) := by
  simp only [polarization, pointedQuadratic, map_mul]
  rw [mul_mul_mul_comm (D.dimensionSign hm i) (D.T i)⁻¹, mul_div_mul_left_eq_div]

theorem columnCharacter_pointed (i j : I) :
    D.columnCharacter j (D.based.basis i) =
      d i * (polarization (D.pointedQuadratic hm) i j : K) := by
  rw [D.polarization_eq, Units.val_div_eq_div_val, Units.val_mul, columnCharacter_basis,
    div_eq_iff (D.dim_ne_zero j)]
  apply mul_left_cancel₀ (mul_ne_zero ((D.T i)⁻¹.ne_zero) ((D.T j)⁻¹.ne_zero))
  rw [D.pointed_balancing hm]
  field_simp

/-- The metric form read off from a pointed modular datum. -/
def pointedForm : PreMetricForm K I where
  q := D.pointedQuadratic hm
  inv := D.pointedQuadratic_inv hm
  polar_mul i j l := by
    have h := congrArg (D.columnCharacter l) (hm i j)
    rw [map_mul (D.columnCharacter l), D.columnCharacter_pointed hm, D.columnCharacter_pointed hm,
      D.columnCharacter_pointed hm, D.dimension_mul hm, mul_mul_mul_comm (d i) _ (d j)] at h
    apply Units.ext
    rw [Units.val_mul]
    exact mul_left_cancel₀ (mul_ne_zero (D.dim_ne_zero i) (D.dim_ne_zero j)) h

theorem pointedForm_sMatrix (i j : I) :
    D.S i j = d i * d j * (D.pointedForm hm).pointedS i j := by
  have h := D.columnCharacter_pointed hm i j
  rw [columnCharacter_basis, div_eq_iff (D.dim_ne_zero j)] at h
  exact h.trans (mul_right_comm _ _ _)

/-- A radical element would give a row proportional to the vacuum row,
contradicting orthogonality. -/
theorem pointedForm_isMetric : (D.pointedForm hm).IsMetric := by
  intro i hi
  by_contra ne
  have nt : i ≠ D.vacuum := by rwa [D.vacuum_eq_one hm]
  have h := D.row_orthogonality i D.vacuum
  rw [ite_eq_right nt, D.dual_eq_inv hm, D.vacuum_eq_one hm, inv_one, ← D.vacuum_eq_one hm] at h
  apply mul_ne_zero (D.dim_ne_zero i) D.globalDimension_ne_zero
  refine Eq.trans ?_ h
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [D.pointedForm_sMatrix hm i j, PreMetricForm.pointedS, hi, Units.val_one, mul_one,
      pow_two, mul_assoc]

end Labels

end CatLib.ModularDatum
