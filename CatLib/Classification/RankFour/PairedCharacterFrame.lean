/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:32:34 +08:00
-/
module

public import CatLib.Classification.RankFour.RealCharacterFrame
public import CatLib.Classification.RankFour.CubicMinimalMass
public import CatLib.FusionRing.Dimension.CasimirCharacterSpectrum

/-! # Real character frames with a specified conjugate pair -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open Matrix Polynomial
open scoped Classical Matrix

/-- Invertibility of the character matrix exhausts the normalized real rows. -/
theorem RealCharacterFrame.exhaustive {P : Parameters} {d v : Fin 4 → ℝ}
    (R : RealCharacterFrame P d) (c : P.IsCharacter v) : ∃ i, R.row i=v := by
  by_contra! none
  have hz : R.row *ᵥ v=0 := by
    funext i
    exact symmetric_table_characters_orthogonal (fun i j k => (P.tensor i j k:ℝ))
      (fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl)
      (R.character i).2 c.2 (none i)
  have z := (mulVec_injective_iff_isUnit.mpr R.independent) (hz.trans (Matrix.mulVec_zero _).symm)
  exact one_ne_zero (c.1.symm.trans (congrFun z 0))

/-- Prescribe two distinct rows, even if their formal codegrees agree. -/
theorem paired_real_frame (P : Parameters) (assoc : Associative P.tensor) {a b : Fin 4 → ℂ}
    (ca : P.IsCharacter a) (cb : P.IsCharacter b) (ne : a≠b) :
    ∃ R : RealCharacterFrame P (fun i => (a i).re), ∀ i, (R.row 1 i:ℂ)=b i := by
  have char {c : Fin 4 → ℂ} (h : P.IsCharacter c) : P.IsCharacter (fun i => (c i).re) := by
    refine ⟨by simp [h.1],fun i j => ?_⟩
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast,h.real,h.2]
  obtain ⟨R⟩ := P.exists_realCharacterFrame assoc _ (char ca)
  obtain ⟨j,hj⟩ := R.exhaustive (char cb)
  have jn : j≠0 := by
    rintro rfl
    have eq := R.first.symm.trans hj
    exact ne (funext fun i => (ca.real i).symm.trans ((congrArg ((↑):ℝ→ℂ) (congrFun eq i)).trans (cb.real i)))
  let π := Equiv.swap 1 j
  refine ⟨⟨fun i => R.row (π i),fun i => R.character _,?_,?_⟩,?_⟩
  · rw [show π 0=0 from Equiv.swap_apply_of_ne_of_ne (by decide) jn.symm]; exact R.first
  · exact linearIndependent_row_iff_isUnit.mp ((linearIndependent_row_iff_isUnit.mpr R.independent).comp π π.injective)
  · intro i
    change (R.row (π 1) i:ℂ)=b i
    rw [Equiv.swap_apply_left,hj]
    exact cb.real i

/-- The diagonalization of the Casimir retains the order of the rows. -/
theorem RealCharacterFrame.casimirPolynomial {P : Parameters} {d : Fin 4 → ℝ} (R : RealCharacterFrame P d) :
    tensorCasimirPolynomial P.tensor=∏ j,(X-C (R.degree j:ℂ)) := by
  let A (i : Fin 4) := Matrix.of (fun j k => (P.tensor i j k:ℂ))
  let M := R.row.map Complex.ofReal
  have sym (i) : (A i)ᵀ=A i := by
    ext j k
    change (P.tensor i k j:ℂ)=P.tensor i j k
    congr 1; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have un : IsUnit M := R.independent.map (Complex.ofRealHom.mapMatrix : _ →+* Matrix (Fin 4) (Fin 4) ℂ)
  have eig (i) : M*A i=diagonal (fun j => M j i)*M := by
    ext j k
    have val := congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => (m j k:ℂ)) (R.diagonalizes i)
    simpa [M,A,Matrix.mul_apply,Matrix.diagonal_apply] using val
  have cp := CasimirSignBlocks.character_casimir_charpoly A M (fun i j => M j i) un sym eig
  refine cp.trans ?_
  simp [M,RealCharacterFrame.degree]

end CatLib.RankFour.Parameters
