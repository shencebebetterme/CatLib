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
      simp [H,map_zsmul,zsmul_eq_mul]
    have vec := congrFun (h.character_eigen_dual (H a) mult) i
    change (∑ j, A i j * H a j) = H a i * f a
    exact vec.trans (mul_comm ..)
  have spec := Matrix.charpoly_eq_of_mul_eq_mul (show H.transpose.det ≠ 0 by simpa using nonsing) eq
  rw [Matrix.charpoly_diagonal] at spec
  exact (t.codegreeMatrix.charpoly_map (Int.castRingHom ℂ)).symm.trans spec

end CatLib.FusionTable
