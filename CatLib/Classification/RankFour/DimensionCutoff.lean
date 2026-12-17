/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:37:36 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionRing.Table.MultiplicityBounds
public import CatLib.Classification.RankFour.Signs

/-! # Coefficient and Casimir bounds for the rank-four census

Lemma 2.1 and §§10–11 of the rank-four paper use the positive Frobenius–Perron
character to bound individual multiplicities and the diagonal of the Casimir.
The general row-norm estimate is in the fusion-table dimension bounds.
-/

@[expose] public section
noncomputable section

namespace CatLib.RankFour

/-- The explicit diagonal entry used to prune the self-dual parameter search in §11.2. -/
theorem Parameters.casimir_one_one (P : Parameters) :
    P.casimir 1 1 = 2 + P.a^2 + 2*P.b^2 + 2*P.c^2 + P.d^2 + 2*P.e^2 + P.f^2 := by
  simp [Parameters.casimir, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_four,
    Parameters.tensor, selfDualTable]
  ring

/-- The diagonal and trace bounds for the integer Casimir in the parameter presentation. -/
theorem Parameters.casimir_bounds (P : Parameters) {t : FusionTable 4} (h : t.Laws 0 id)
    (ht : ∀ i j k, P.tensor i j k = (t i j k : ℤ)) :
    (∀ i, (P.casimir i i : ℝ) ≤ t.globalFPDim) ∧ (P.casimir.trace : ℝ) ≤ 4*t.globalFPDim := by
  have diag (j : Fin 4) : (P.casimir j j : ℝ) ≤ t.globalFPDim := by
    simpa only [Parameters.casimir, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, ht, Int.cast_sum, Int.cast_mul, Int.cast_natCast, sq] using h.casimir_diagonal_le j
  refine ⟨diag, ?_⟩
  calc
    (P.casimir.trace : ℝ) = ∑ i, (P.casimir i i : ℝ) := by simp [Matrix.trace]
    _ ≤ ∑ _i : Fin 4, t.globalFPDim := Finset.sum_le_sum fun i _ => diag i
    _ = 4*t.globalFPDim := by simp

/-- Theorem 1.2's dimension cutoff forces the integer search domain 0,…,31. -/
theorem coefficients_le_31_of_globalFPDim_lt {t : FusionTable 4} {u dual} (h : t.Laws u dual)
    (hD : t.globalFPDim < 1000) (i j k : Fin 4) : t i j k ≤ 31 := by
  have sq := Finset.single_le_sum (f := fun l => (t.fpDim l)^2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
  change (t.fpDim i)^2 ≤ t.globalFPDim at sq
  have le := h.coefficient_le_fpDim i j k
  by_contra! bad
  have cast : (32 : ℝ) ≤ t i j k := by exact_mod_cast bad
  nlinarith only [sq, hD, le, cast, sq_nonneg (t.fpDim i - 32)]

open CategoryTheory

/-- The actual fusion multiplicities of any rank-four category below the
global dimension cutoff obey the census bound, independently of its pivot. -/
theorem category_multiplicities_le_31 {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (hr : Fintype.card (SimpleClass C) = 4)
    (hD : fusionGlobalFPDim (C := C) ℂ < 1000) (X Y Z : SimpleClass C) :
    fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 := by
  let e := (Fintype.equivFinOfCardEq hr).symm
  obtain ⟨i, rfl⟩ := e.surjective X
  obtain ⟨j, rfl⟩ := e.surjective Y
  obtain ⟨k, rfl⟩ := e.surjective Z
  exact coefficients_le_31_of_globalFPDim_lt (categoryTable_laws ℂ e)
    ((categoryTable_globalFPDim ℂ e).trans_lt hD) i j k

end CatLib.RankFour
