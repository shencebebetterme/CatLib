/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:45:22 +08:00
-/
module

public import CatLib.Modular.PointedMatrices

/-! # Recognizing pointed matrices by row operations

Divide both indices of S by their dimensions. For a pointed
realization the resulting rows are the characters of the metric
group. Distinctness, closure and the inverse test recover that group
on the original labels. The product test checks both the dimension
signs and balancing against T. No group structure, multiplication
table or metric form needs to be supplied with the matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
variable {I : Type*} {u : I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- Normalized row, after removing the two dimension signs. -/
def normalizedRow (u : I) (S : Matrix I I ℂ) (i j : I) : ℂ :=
  S i j / (S u i * S u j)

/-- A finite test on the entries of two proposed matrices. Products
and inverses are looked up among the rows. The diagonal stores inverse
twists, so the balancing test uses T at the product on the left. -/
structure PointedRows (u : I) (S : Matrix I I ℂ) (T : I → ℂ) : Prop where
  vacuum : S u u = 1
  sign (i : I) : S u i ^ 2 = 1
  nonzero (i : I) : T i ≠ 0
  distinct : Function.Injective (normalizedRow u S)
  product (i j : I) : ∃ m,
    normalizedRow u S m = normalizedRow u S i * normalizedRow u S j ∧
    S u m = S u i * S u j ∧ T m * normalizedRow u S i j = T i * T j
  inverse (i : I) : ∃ j,
    normalizedRow u S j * normalizedRow u S i = 1 ∧ T j = T i

namespace PointedRows
variable (h : PointedRows u S T)

include h in
theorem dimension_ne_zero (i : I) : S u i ≠ 0 := by
  intro hz
  have a := h.sign i
  rw [hz] at a
  norm_num at a

include h in
theorem row_vacuum : normalizedRow u S u = 1 := by
  funext i
  rw [normalizedRow,h.vacuum,one_mul,div_self (h.dimension_ne_zero i)]
  rfl

/-- The group obtained from the row products. -/
@[instance_reducible] def labelGroup : CommGroup I :=
  commGroupOfLabeledUnits (normalizedRow u S) h.distinct u
    (fun i j => (h.product i j).choose) (fun i => (h.inverse i).choose)
    h.row_vacuum (fun i j => (h.product i j).choose_spec.1) (fun i => (h.inverse i).choose_spec.1)

/-- Reconstruct the signed metric form. Both components are forced:
the character is the vacuum row and the metric form is that row
divided by the diagonal. -/
theorem pointedEntries [Fintype I] (h : PointedRows u S T) : PointedEntries u S T := by
  let := h.labelGroup
  have prod (i j : I) : normalizedRow u S (i * j) =
      normalizedRow u S i * normalizedRow u S j ∧ S u (i * j) = S u i * S u j ∧
      T (i * j) * normalizedRow u S i j = T i * T j :=
    (h.product i j).choose_spec
  let χ : I →* ℂˣ := MonoidHom.mk' (fun i => Units.mk0 (S u i) (h.dimension_ne_zero i))
    (fun i j => Units.ext (prod i j).2.1)
  have sign (i) : χ i ^ 2 = 1 := Units.ext (h.sign i)
  let q := fun i => χ i / Units.mk0 (T i) (h.nonzero i)
  have polar (i j) : (polarization q i j : ℂ) = normalizedRow u S i j := by
    simp only [polarization,q,Units.val_div_eq_div_val,Units.val_mul]
    change (S u (i*j) / T (i*j)) / (S u i / T i * (S u j / T j)) = _
    rw [(prod i j).2.1]
    field_simp [h.dimension_ne_zero,h.nonzero]
    exact (prod i j).2.2.symm
  let Q : PreMetricForm ℂ I := {
    q := q
    inv i := by
      have ht : T i⁻¹ = T i := (h.inverse i).choose_spec.2
      have hd : (χ i)⁻¹ = χ i := inv_eq_of_mul_eq_one_right (by rw [← pow_two,sign])
      simp only [q,map_inv,ht,hd]
    polar_mul i j l := by
      apply Units.ext
      rw [Units.val_mul,polar,polar,polar,(prod i j).1,Pi.mul_apply] }
  refine ⟨inferInstance,Q,χ,rfl,?_,sign,?_,?_⟩
  · intro i hi
    apply h.distinct
    change normalizedRow u S i = normalizedRow u S u
    rw [h.row_vacuum]
    funext j
    rw [← polar,show polarization q i j = 1 from hi j,Units.val_one]
    rfl
  · intro i j
    change S i j = S u i * S u j * (polarization q i j : ℂ)
    rw [polar,normalizedRow,mul_div_cancel₀ _ (mul_ne_zero (h.dimension_ne_zero i)
      (h.dimension_ne_zero j))]
  · intro i
    change T i = (S u i * ((q i) : ℂ))⁻¹
    simp only [q,Units.val_div_eq_div_val]
    change T i = (S u i * (S u i / T i))⁻¹
    rw [← mul_div_assoc,← pow_two,h.sign,one_div,inv_inv]

end PointedRows


variable [Fintype I]

/-- The signed metric test and the finite row test are equivalent. -/
theorem PointedEntries.rows (h : PointedEntries u S T) : PointedRows u S T := by
  obtain ⟨_,Q,χ,rfl,hm,hχ,hs,ht⟩ := h
  let b (j) := MonoidHom.mk' (fun i => polarization Q.q i j) (fun i l => Q.polar_mul i l j)
  have dim (i) : S 1 i = (χ i : ℂ) := by
    rw [hs,map_one,Units.val_one,one_mul,PreMetricForm.pointedS,
      show polarization Q.q 1 i = 1 from (b i).map_one,Units.val_one,mul_one]
  have row (i j) : normalizedRow 1 S i j = (b j i : ℂ) := by
    rw [normalizedRow,dim,dim,hs,mul_div_cancel_left₀ _ (mul_ne_zero (χ i).ne_zero (χ j).ne_zero)]
    rfl
  have mult (i j) : normalizedRow 1 S (i*j) = normalizedRow 1 S i * normalizedRow 1 S j := by
    funext k
    rw [Pi.mul_apply,row,row,row,map_mul,Units.val_mul]
  refine ⟨by rw [dim,map_one,Units.val_one],?_,?_,?_,?_,?_⟩
  · intro i
    rw [dim,← Units.val_pow_eq_pow_val,hχ,Units.val_one]
  · intro i
    rw [ht]
    exact inv_ne_zero (mul_ne_zero (χ i).ne_zero (Q.q i).ne_zero)
  · intro i j h
    apply div_eq_one.mp
    apply hm
    intro l
    change b l (i / j) = 1
    rw [map_div,div_eq_one]
    apply Units.ext
    rw [← row,← row,h]
  · intro i j
    refine ⟨i*j,mult i j,by rw [dim,dim,dim,map_mul,Units.val_mul],?_⟩
    rw [ht,ht,ht,row,map_mul,Units.val_mul]
    change ((χ i : ℂ) * χ j * Q.q (i*j))⁻¹ * (polarization Q.q i j : ℂ) = _
    rw [polarization,Units.val_div_eq_div_val,Units.val_mul]
    field_simp
  · intro i
    refine ⟨i⁻¹,?_,?_⟩
    · rw [← mult,inv_mul_cancel]
      funext j
      rw [row,map_one,Units.val_one]
      rfl
    · have hi : (χ i)⁻¹ = χ i := inv_eq_of_mul_eq_one_right (by rw [← pow_two,hχ])
      rw [ht,ht,Q.inv,map_inv,hi]

/-- Joint realizability with all dimensions of square one, using only
the row test on the given entries. -/
theorem jointRealizable_pointed_iff_rows :
    (JointRealizable u S T ∧ ∀ i, S u i ^ 2 = 1) ↔ PointedRows u S T :=
  jointRealizable_pointed_iff.trans ⟨PointedEntries.rows,PointedRows.pointedEntries⟩

end CatLib.ModularDatum
