/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:09:37 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Presentation
public import CatLib.LinearAlgebra.MatrixInertia

/-! # Nullity of an integral presentation -/

@[expose] public section
namespace Matrix

variable {ι κ G : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [AddCommGroup G] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {φ : (ι → ℤ) →+ G}

/-- Congruent integral forms have the same inertia indices, even when the
sets of generators are different. -/
theorem Congruent.inertia (h : Congruent A B) (ha : A.IsSymm) :
    (A.map (Int.cast : ℤ → ℝ)).posInertia = (B.map (Int.cast : ℤ → ℝ)).posInertia ∧
    (A.map (Int.cast : ℤ → ℝ)).negInertia = (B.map (Int.cast : ℤ → ℝ)).negInertia := by
  obtain ⟨e, M, hM, he⟩ := h.exists_equiv
  rw [← posInertia_map_intCast_mul_mul_transpose ha M hM.ne_zero,
    ← negInertia_map_intCast_mul_mul_transpose ha M hM.ne_zero, ← he,
    posInertia_map_intCast_eq_of_equiv e (B.submatrix e e) B (fun _ _ => rfl),
    negInertia_map_intCast_eq_of_equiv e (B.submatrix e e) B (fun _ _ => rfl)]
  exact ⟨rfl, rfl⟩

/-- The exponent in the normalized surgery formula is the free rank of
the abelian group presented by a symmetric matrix. -/
theorem Presents.finrank_eq_nullity (h : A.Presents φ) (ha : A.IsSymm) :
    Module.finrank ℤ G = Fintype.card ι - (A.map (Int.cast : ℤ → ℝ)).posInertia -
      (A.map (Int.cast : ℤ → ℝ)).negInertia := by
  obtain ⟨r, k, B, hB, hb, hc⟩ := exists_congruent_fromBlocks_zero ha
  have hk := (h.exists_torsion_equiv hb hc).1
  have hi := (posInertia_add_negInertia_map_intCast_of_det_ne_zero hB hb).trans
    (Fintype.card_fin r)
  obtain ⟨hp, hn⟩ := hc.inertia ha
  obtain ⟨e, _⟩ := hc.exists_equiv
  have hcard := Fintype.card_congr e
  have hz : (0 : Matrix (Fin k) (Fin k) ℝ).posInertia = 0 := by
    rw [← diagonal_zero, posInertia_diagonal]
    simp
  have hz' : (0 : Matrix (Fin k) (Fin k) ℝ).negInertia = 0 := by
    rw [negInertia_eq_posInertia_neg, neg_zero, hz]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  simp only [hp, hn, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, posInertia_fromBlocks_zero,
    negInertia_fromBlocks_zero, hz, hz']
  omega

end Matrix
