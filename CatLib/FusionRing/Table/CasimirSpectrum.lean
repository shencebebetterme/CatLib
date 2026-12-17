/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:59:21 +08:00
-/
module

public import CatLib.FusionRing.Table.CodegreeMatrix
public import CatLib.FusionRing.Table.BasedRing
public import CatLib.FusionRing.CharacterNorm

/-! # The full formal-codegree spectrum of a fusion table -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open Matrix Polynomial
open scoped Classical Matrix
variable {n : ℕ} {t : FusionTable n} {u : Fin n} {dual : Fin n → Fin n}

/-- A one-dimensional character of a fusion ring of rank at least two
has squared norm strictly greater than one. Some nonunit basis element has
nonzero character value, since the unit occurs in X* ⊗ X. -/
theorem Laws.one_lt_character_norm_sq (h : t.Laws u dual) (other : ∃ i, i ≠ u)
    (χ : h.regularAlgebra →+* ℂ) : 1 < ∑ i, ‖χ (h.basis i)‖^2 := by
  have nonzero : ∃ j, j ≠ u ∧ χ (h.basis j) ≠ 0 := by
    by_contra! vanish
    obtain ⟨i,hi⟩ := other
    have product := congrArg χ (h.basis_mul (dual i) i)
    rw [map_mul,vanish i hi,mul_zero,map_sum,Finset.sum_eq_single u] at product
    · simp [h.coeff_unit,h.dual_involutive,h.basis_unit] at product
    · intro j _ hj
      simp [vanish j hj]
    · simp
  obtain ⟨j,ne,nz⟩ := nonzero
  have pos : 0 < ∑ i ∈ Finset.univ.erase u, ‖χ (h.basis i)‖^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,sq_pos_of_pos (norm_pos_iff.mpr nz)⟩
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  simpa [h.basis_unit] using pos

/-- A fusion matrix is normal whenever this label commutes with its dual.
This is automatic for every label of a commutative fusion ring. -/
theorem Laws.regular_isStarNormal (h : t.Laws u dual) (i : Fin n)
    (comm : ∀ j, t (dual i) i j = t i (dual i) j) : IsStarNormal (t.regular i) := by
  constructor
  change (t.regular i).transpose * t.regular i = t.regular i * (t.regular i).transpose
  rw [←h.regular_dual,h.regular_mul,h.regular_mul]
  simp only [comm]

/-- Lemma 2.1, including multiplicities. A complete family of distinct
characters gives the entire characteristic polynomial of the integral Casimir.
Dual partners may have different character values. -/
theorem Laws.codegreeMatrix_charpoly (h : t.Laws u dual)
    (χ : Fin n → h.regularAlgebra →+* ℂ) (distinct : Function.Injective χ) :
    t.codegreeMatrix.charpoly.map (Int.castRingHom ℂ) =
      ∏ a, (X - C (∑ i, χ a (h.basis (dual i)) * χ a (h.basis i))) := by
  let H : Matrix (Fin n) (Fin n) ℂ := fun a i => χ a (h.basis i)
  have nonsing : H.det ≠ 0 := (H.isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp (characterRows_linearIndependent h.basis χ distinct))).ne_zero
  let f (a : Fin n) := ∑ i, H a (dual i) * H a i
  let A := t.codegreeMatrix.map (Int.castRingHom ℂ)
  have eq : A * H.transpose = H.transpose * diagonal f := by
    ext i a
    rw [Matrix.mul_diagonal]
    have mult (j k) : H a j * H a k = ∑ l, (t j k l : ℂ) * H a l := by
      change χ a (h.basis j) * χ a (h.basis k) = _
      rw [←map_mul,h.basis_mul,map_sum]
      simp [H,zsmul_eq_mul]
    have vec := congrFun (h.character_eigen_dual (H a) mult) i
    change (∑ j, A i j * H a j) = H a i * f a
    exact vec.trans (mul_comm ..)
  have spec := Matrix.charpoly_eq_of_mul_eq_mul (show H.transpose.det ≠ 0 by simpa using nonsing) eq
  rw [Matrix.charpoly_diagonal] at spec
  exact (t.codegreeMatrix.charpoly_map (Int.castRingHom ℂ)).symm.trans spec

end CatLib.FusionTable
