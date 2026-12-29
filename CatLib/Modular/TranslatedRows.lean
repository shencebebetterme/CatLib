/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:02:37 +08:00
-/
module

public import CatLib.Modular.RibbonMatrixUnitary

/-! # Twist estimates for the sum and difference of two modular rows

For two rows related by an invertible object of order two, their sum is
supported on one sign sector. The vector obtained by adding its conjugate
to its inverse twist recovers the equality case of the sector estimate
without choosing representatives of all the orbits.

See S. Palcoux, *Grothendieck rings of complex fusion categories: rank 5*,
hexagon 2611.00986v3, Lemma 6.1 and §6.3, pp. 9–11.
-/

@[expose] public section
noncomputable section
namespace CatLib.Modular.TranslatedRows
open Matrix Finset
open scoped ComplexConjugate

variable {L : Type*} [Fintype L] [DecidableEq L]
    (S : Matrix L L ℂ) (t : L → ℂ)
    (symm : ∀ i j, S i j = S j i)
    (unitary : Sᴴ * S = 1)
    (norm : ∀ j, ‖t j‖ = 1)
    (modular : S * diagonal (fun j => (t j)⁻¹) * S = diagonal t * S * diagonal t)

include symm unitary in
theorem inner (i j : L) :
    ∑ y, conj (S i y) * S j y = if i = j then 1 else 0 := by
  have h := congrArg (fun m : Matrix L L ℂ => m i j) unitary
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply,
    symm i,symm j] using h

include symm modular in
theorem twisted (i j : L) :
    ∑ y, S i y * (t y)⁻¹ * S j y = t i * S i j * t j := by
  have h := congrArg (fun m : Matrix L L ℂ => m i j) modular
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_apply] at h
  simpa only [Matrix.mul_diagonal,symm j] using h

include symm unitary in
theorem pair_mass {i j : L} (ne : i ≠ j) :
    (∑ y, ‖S i y + S j y‖ ^ 2) = 2 ∧ (∑ y, ‖S i y - S j y‖ ^ 2) = 2 := by
  constructor <;> apply Complex.ofReal_injective <;>
    simp only [Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
      map_add,map_sub,add_mul,sub_mul,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      inner S symm unitary,ite_true,ite_eq_right ne,ite_eq_right ne.symm] <;>
    norm_num

/-- Add the conjugate to the inverse twist of the sum of the two rows. -/
def vector (i j y : L) : ℂ :=
  conj (S i y + S j y) + (S i y + S j y) * (t y)⁻¹

private theorem norm_step {u z : ℂ} (hu : ‖u‖ = 1) :
    ‖conj z + z * u⁻¹‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * (z * u⁻¹ * z).re := by
  rw [norm_add_sq (𝕜 := ℂ),Complex.norm_conj,norm_mul,norm_inv,hu,inv_one,mul_one]
  change ‖z‖ ^ 2 + 2 * ((z * u⁻¹) * conj (conj z)).re + ‖z‖ ^ 2 = _
  rw [Complex.conj_conj]
  ring

include symm unitary norm modular in
theorem vector_mass {i j : L} (ne : i ≠ j)
    (hi : t i = 1) (hij : t i * S i j * t j = S i i)
    (hjj : t j * S j j * t j = S i i) :
    (∑ y, ‖vector S t i j y‖ ^ 2) = 4 + 8 * (S i i).re := by
  have hji : t j * S j i * t i = S i i := by rw [symm j]; linear_combination hij
  have m : (∑ y, (S i y + S j y) * (t y)⁻¹ * (S i y + S j y)) = 4 * S i i := by
    simp only [add_mul,mul_add,sum_add_distrib,twisted S t symm modular,hij,hjj,hji]
    rw [hi]
    ring
  simp only [vector,norm_step (norm _),sum_add_distrib,← mul_sum,← Complex.re_sum,
    m,(pair_mass S symm unitary ne).1]
  norm_num [Complex.mul_re]
  ring

include symm unitary modular in
theorem vector_probe {i j r : L} (ni : i ≠ r) (nj : j ≠ r) :
    (∑ y, vector S t i j y * S r y) = t i * S i r * t r + t j * S j r * t r := by
  simp only [vector,map_add,add_mul,sum_add_distrib,twisted S t symm modular,
    inner S symm unitary,ite_eq_right ni,ite_eq_right nj,add_zero,zero_add]

variable {K : Type*} [Fintype K]

omit [DecidableEq L] in
/-- A norm bound becomes an exact support condition at equality. -/
theorem restriction (v : L → ℂ) (e : K ↪ L) :
    (∑ i, ‖v (e i)‖ ^ 2) ≤ ∑ y, ‖v y‖ ^ 2 ∧
    ((∑ i, ‖v (e i)‖ ^ 2) = ∑ y, ‖v y‖ ^ 2 →
      ∀ u : L → ℂ, (∑ y, v y * u y) = ∑ i, v (e i) * u (e i)) := by
  classical
  let s := univ.map e
  have sub : s ⊆ univ := subset_univ _
  constructor
  · simpa only [s, sum_map] using
      sum_le_sum_of_subset_of_nonneg sub (f := fun y => ‖v y‖ ^ 2) fun _ _ _ => sq_nonneg _
  intro eq u
  have zero : ∑ y ∈ univ \ s, ‖v y‖ ^ 2 = 0 := by
    have h := sum_sdiff (f := fun y => ‖v y‖ ^ 2) sub
    rw [show s = univ.map e from rfl, sum_map,eq] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  have aux := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero
  rw [← sum_map univ e (fun y => v y * u y)]
  exact (sum_subset sub fun y h hy => by
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp (aux y (mem_sdiff.mpr ⟨h,hy⟩))),zero_mul]).symm

omit [Fintype L] [DecidableEq L] in
/-- A pair of columns carrying opposite or equal real entries has twice
the single-column mass. -/
theorem pair_weight (v : L → ℂ) (e : Bool × K ↪ L)
    (x : K → ℝ) {s : ℂ} (ns : ‖s‖ = 1)
    (left : ∀ i, v (e (false,i)) = x i) (right : ∀ i, v (e (true,i)) = s * x i) :
    (∑ j, ‖v (e j)‖ ^ 2) = 2 * ∑ i, x i ^ 2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [left,right,norm_mul,ns,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,two_mul]

end CatLib.Modular.TranslatedRows
