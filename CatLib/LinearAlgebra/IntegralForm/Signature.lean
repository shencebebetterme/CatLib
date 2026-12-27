/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:12:56 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Congruence
public import CatLib.LinearAlgebra.MatrixInertia

/-! # Signature under integral congruence and reindexing -/

@[expose] public section
namespace Matrix
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}

/-- Sylvester's law in the form used by presentations on different index types. -/
theorem Congruent.signature_eq (h : Congruent A B) (ha : A.IsSymm) :
    (B.map (Int.cast : ℤ → ℝ)).signature = (A.map (Int.cast : ℤ → ℝ)).signature := by
  obtain ⟨e, M, hM, he⟩ := h.exists_equiv
  unfold signature
  rw [← posInertia_map_intCast_mul_mul_transpose ha M hM.ne_zero,
    ← negInertia_map_intCast_mul_mul_transpose ha M hM.ne_zero, ← he,
    posInertia_map_intCast_eq_of_equiv e (B.submatrix e e) B fun _ _ => rfl,
    negInertia_map_intCast_eq_of_equiv e (B.submatrix e e) B fun _ _ => rfl]

end Matrix
