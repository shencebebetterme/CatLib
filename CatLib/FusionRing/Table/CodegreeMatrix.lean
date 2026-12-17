/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:22:50 +08:00
-/
module

public import CatLib.FusionRing.Table.Subrings
public import CatLib.FusionRing.Table.Spectral
public import Mathlib.Analysis.Matrix.Spectrum
public import CatLib.FusionRing.Dimension.FPDimIntegrality

/-! # Formal codegrees from a numbered fusion table -/
@[expose] public section
namespace CatLib.FusionTable
open Matrix Polynomial

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {dual : Fin n → Fin n}

/-- Dual basis elements have the same FP dimension since their fusion
matrices are transposes. -/
theorem Laws.fpDim_dual (h : t.Laws u dual) (i : Fin n) : t.fpDim (dual i) = t.fpDim i := by
  have tr : (t.characterMatrix (dual i)).map Complex.ofReal =
      ((t.characterMatrix i).map Complex.ofReal).transpose := by
    ext j k
    exact congrArg (fun x : ℕ => ((x : ℝ) : ℂ)) (h.reciprocity i k j).symm
  simp only [fpDim, tr, Matrix.spectralRadius_transpose]

/-- The integral Casimir operator in the simple basis. The transpose
implements duality, including when two basis elements are dual partners. -/
def codegreeMatrix {n : ℕ} (t : FusionTable n) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ i, let M := Matrix.of fun j k => (t i j k : ℤ); M*M.transpose

/-- Every character is an eigenvector of the Casimir operator, with its
formal codegree given by the dual pairing. -/
theorem Laws.character_eigen_dual {n : ℕ} {t : FusionTable n} {u dual} (h : t.Laws u dual)
    (d : Fin n → ℂ)
    (product : ∀ i j, d i*d j=∑ k,(t i j k:ℂ)*d k) :
    t.codegreeMatrix.map (Int.castRingHom ℂ) *ᵥ d = (∑ i,d (dual i)*d i) • d := by
  classical
  let M (i : Fin n) := Matrix.of fun j k => (t i j k : ℂ)
  have eigen (i) : M i *ᵥ d=d i • d := funext fun j => (product i j).symm
  have transpose (i) : (M i).transpose=M (dual i) := by
    ext j k
    change (t i k j : ℂ)=(t (dual i) j k : ℂ)
    exact_mod_cast h.reciprocity i k j
  have matrix : t.codegreeMatrix.map (Int.castRingHom ℂ)=∑ i,M i*M (dual i) := by
    rw [←RingHom.mapMatrix_apply]
    simp only [codegreeMatrix,map_sum,map_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (M i * ·) (transpose i)
  rw [matrix,sum_mulVec]
  simp only [←mulVec_mulVec,eigen,mulVec_smul,smul_smul,←Finset.sum_smul]

/-- A character taking equal values on duals is an eigenvector of the
Casimir operator, with eigenvalue its sum of squares. -/
theorem Laws.character_eigen {n : ℕ} {t : FusionTable n} {u dual} (h : t.Laws u dual)
    (d : Fin n → ℂ) (dual_eq : ∀ i, d (dual i)=d i)
    (product : ∀ i j, d i*d j=∑ k,(t i j k:ℂ)*d k) :
    t.codegreeMatrix.map (Int.castRingHom ℂ) *ᵥ d = (∑ i,d i^2) • d := by
  simpa only [dual_eq,←pow_two] using h.character_eigen_dual d product

/-- A character taking equal values on duals has squared norm equal to a
root of the same Casimir polynomial in every numbering and rank. -/
theorem Laws.character_root {n : ℕ} {t : FusionTable n} {u dual} (h : t.Laws u dual)
    (d : Fin n → ℂ) (nonzero : d≠0) (dual_eq : ∀ i, d (dual i)=d i)
    (product : ∀ i j, d i*d j=∑ k,(t i j k:ℂ)*d k) :
    aeval (∑ i,d i^2) t.codegreeMatrix.charpoly=0 := by
  have sp := PositiveBasis.spectrum_integer_matrix t.codegreeMatrix (∑ i,d i^2)
  have dec : (fun a b : Fin n => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [dec] at sp
  exact sp.mp ((mem_spectrum_iff_mulVec_eigen _ _).mpr ⟨d,nonzero,h.character_eigen d dual_eq product⟩)

end CatLib.FusionTable
