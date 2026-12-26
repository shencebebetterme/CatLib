/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionRing.FusionSupport
public import CatLib.FusionRing.RegularTrace

@[expose] public section
/-!
# Characters fixed by the involution, negative on an element of order two

Distinct characters of a commutative based ring are orthogonal. When a basis element `g` of
square one sends no basis element to its dual, the element `(1 - g) * ∑ h.basis i * h.basis i` is fixed by
the involution and not zero, so some character does not vanish on it. That character is `-1` at
`g` and, by orthogonality, is fixed by the involution.
-/

open Module Matrix

namespace CatLib.BasedRingData

variable {ι A : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
  (h : BasedRingData ι A) {k : Type*} [Field k]

omit [DecidableEq ι] in
/-- Distinct characters are orthogonal. -/
theorem sum_map_dual_mul_map_eq_zero (φ χ : A →+* k) {j : ι}
    (hj : φ (h.basis j) ≠ χ (h.basis j)) : ∑ i, φ (h.basis (h.dual i)) * χ (h.basis i) = 0 := by
  classical
  have hexp : ∀ (ψ : A →+* k) (m n : ι),
      ψ (h.basis m) * ψ (h.basis n) = ∑ l, (h.basis.repr (h.basis m * h.basis n) l : k) * ψ (h.basis l) := fun ψ m n => by
    rw [← map_mul]
    conv_lhs => rw [← h.basis.sum_repr (h.basis m * h.basis n)]
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
  have key : φ (h.basis j) * ∑ i, φ (h.basis (h.dual i)) * χ (h.basis i) =
      χ (h.basis j) * ∑ i, φ (h.basis (h.dual i)) * χ (h.basis i) := by
    calc φ (h.basis j) * ∑ i, φ (h.basis (h.dual i)) * χ (h.basis i)
        = ∑ i, ∑ m, (h.basis.repr (h.basis j * h.basis (h.dual i)) (h.dual m) : k) * (φ (h.basis (h.dual m)) * χ (h.basis i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, hexp, Finset.sum_mul, ← Equiv.sum_comp h.dual]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m, ∑ i, (h.basis.repr (h.basis j * h.basis m) i : k) * (φ (h.basis (h.dual m)) * χ (h.basis i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
          have hc := h.coeff_cyclic m j (h.dual i)
          rw [h.dual_involutive, PositiveBasis.coeff, PositiveBasis.coeff, mul_comm (h.basis m)] at hc
          rw [hc]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_left_comm, hexp, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  exact (mul_eq_mul_right_iff.1 key).resolve_left hj

/-- The matrix of the image of an element under the involution is the transpose. -/
theorem leftMulMatrix_dual (x : A) :
    Algebra.leftMulMatrix h.basis (h.dualLinearMap x) = (Algebra.leftMulMatrix h.basis x)ᵀ := by
  rw [← h.basis.sum_repr x]
  simp only [map_sum, map_zsmul, Matrix.transpose_sum, Matrix.transpose_smul, h.dualLinearMap_basis]
  refine Finset.sum_congr rfl fun i _ => congrArg (h.basis.repr x i • ·) ?_
  ext m n
  rw [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
  change h.coeff (h.dual i) n m = h.coeff i m n
  exact (h.coeff_left_dual i m n).symm

/-- A basis element of square one which sends no basis element to its dual is `-1` at a character
which is fixed by the involution and whose squares at the basis do not sum to zero. -/
theorem exists_ringHom_eq_neg_one [IsAlgClosed k] [CharZero k]
    {e g : ι} (he : h.basis e = 1) (hg : h.basis g * h.basis g = 1) {π : ι → ι}
    (hπ : ∀ i, h.basis g * h.basis i = h.basis (π i)) (hne : ∀ i, π i ≠ h.dual i) :
    ∃ χ : A →+* k, χ (h.basis g) = -1 ∧ (∀ i, χ (h.basis (h.dual i)) = χ (h.basis i)) ∧
      ∑ i, χ (h.basis i) * χ (h.basis i) ≠ 0 := by
  have hfix : h.dual e = e := h.basis.injective (by
    have := h.dualLinearMap_one
    rwa [← he, h.dualLinearMap_basis] at this)
  have hτ : ∀ x, h.tau x = h.basis.repr x e := fun x => by
    rw [← h.tau_mul_dual x e, hfix, he, mul_one]
  have hcoef : ∀ i j, h.basis.repr (h.basis i * h.basis j) e = if i = h.dual j then 1 else 0 := fun i j => by
    rw [← hτ, h.tau_mul]
    convert rfl
  have hgσ : h.dual g = g := by
    have h1 := hcoef g g
    rw [hg, ← he, h.basis.repr_self, Finsupp.single_eq_same] at h1
    by_contra hgg
    rw [ite_eq_right (Ne.symm hgg)] at h1
    exact one_ne_zero h1
  set q := (1 - h.basis g) * ∑ i, h.basis i * h.basis i with hq
  have hstar : h.dualLinearMap q = q := by
    rw [hq, h.dualLinearMap_mul, map_sub, h.dualLinearMap_one, map_sum, mul_comm]
    conv_rhs => rw [← Equiv.sum_comp h.dual]
    simp only [h.dualLinearMap_mul, h.dualLinearMap_basis, hgσ]
  set L := Algebra.leftMulMatrix h.basis q
  have hL : Lᵀ = L := by rw [← leftMulMatrix_dual h, hstar]
  have hpos : 0 < L e e := by
    rw [show L e e = h.basis.repr (q * h.basis e) e from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _, he,
      mul_one, hq, sub_mul, one_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨e, Finset.mem_univ _, ?_⟩ <;>
      rw [map_sub, Finsupp.sub_apply, hcoef, ← mul_assoc, hπ, hcoef, ite_eq_right (hne _), sub_zero]
    · split_ifs <;> norm_num
    · rw [ite_eq_left hfix.symm]; norm_num
  have htr : (scalarLeftMul h.basis k (q * q)).trace ≠ 0 := by
    have hint : 0 < (L * L).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ?_)
        ⟨e, Finset.mem_univ _, Finset.sum_pos' (fun j _ => ?_)
          ⟨e, Finset.mem_univ _, mul_pos hpos hpos⟩⟩ <;>
        rw [show L j _ = L _ j from congrFun (congrFun hL _) j] <;> exact mul_self_nonneg _
    have hcast : (scalarLeftMul h.basis k (q * q)).trace = (((L * L).trace : ℤ) : k) := by
      simp [L, Matrix.trace, Matrix.mul_apply]
    rw [hcast]
    exact Int.cast_ne_zero.2 hint.ne'
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ ∈ (scalarLeftMul h.basis k (q * q)).charpoly.roots, μ ≠ 0 := by
    by_contra! hall
    exact htr (by rw [Matrix.trace_eq_sum_roots_charpoly, Multiset.sum_eq_zero hall])
  obtain ⟨χ, hχ⟩ := exists_ringHom_of_isRoot_charpoly (b := h.basis) (q * q) (μ := μ)
    (Matrix.mem_spectrum_iff_isRoot_charpoly.2
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hμ))
  have hq0 : χ q ≠ 0 := fun h0 => hμ0 (by rw [← hχ, map_mul, h0, mul_zero])
  rw [hq, map_mul, map_sub, map_one, mul_ne_zero_iff, map_sum] at hq0
  simp only [map_mul] at hq0
  have hsq : χ (h.basis g) = -1 := by
    refine (mul_self_eq_one_iff.1 ?_).resolve_left fun h1 => hq0.1 (by rw [h1, sub_self])
    rw [← map_mul, hg, map_one]
  refine ⟨χ, hsq, fun j => ?_, hq0.2⟩
  let φ : A →+* k := χ.comp
    { toFun := h.dualLinearMap
      map_one' := h.dualLinearMap_one
      map_mul' := fun x y => by rw [h.dualLinearMap_mul, mul_comm]
      map_zero' := map_zero _
      map_add' := map_add _ }
  by_contra hj
  refine hq0.2 ?_
  rw [← sum_map_dual_mul_map_eq_zero h φ χ (j := j) (by simpa [φ] using hj)]
  exact Finset.sum_congr rfl fun i _ => by simp [φ, h.dual_involutive i]

end CatLib.BasedRingData
