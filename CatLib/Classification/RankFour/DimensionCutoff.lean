module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Dimension.PositiveCharacter
public import CatLib.Classification.RankFour.Signs

/-! # Coefficient and Casimir bounds for the rank-four census

Lemma 2.1 and §§10–11 of the rank-four paper use the positive Frobenius–Perron
character to bound individual multiplicities and the diagonal of the Casimir.
The row-norm estimate below works in every rank, with arbitrary duality.
-/

@[expose] public section
noncomputable section

namespace CatLib.FusionTable

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {dual : Fin n → Fin n}

/-- Dual basis elements have the same FP dimension since their fusion
matrices are transposes. -/
theorem Laws.fpDim_dual (h : t.Laws u dual) (i : Fin n) : t.fpDim (dual i) = t.fpDim i := by
  have tr : (t.characterMatrix (dual i)).map Complex.ofReal =
      ((t.characterMatrix i).map Complex.ofReal).transpose := by
    ext j k
    exact congrArg (fun x : ℕ => ((x : ℝ) : ℂ)) (h.reciprocity i k j).symm
  simp only [fpDim, tr, Matrix.spectralRadius_transpose]

/-- The squared norm of a row of the fusion matrix of i is at most FPdim(i)².
Use reciprocity to estimate each summand, then sum the character equation. -/
theorem Laws.fusion_row_norm_le (h : t.Laws u dual) (i j : Fin n) :
    ∑ k, (t i j k : ℝ)^2 ≤ (t.fpDim i)^2 := by
  obtain ⟨d, hd⟩ := h.exists_dimensionCharacter
  have dualEq : d (dual i) = d i := (hd.fpDim_eq _).symm.trans ((h.fpDim_dual i).trans (hd.fpDim_eq _))
  have bound (k) : (t i j k : ℝ) * d j ≤ d i * d k := by
    rw [h.reciprocity i j k, ← dualEq, hd.map_mul]
    exact Finset.single_le_sum (f := fun l => (t (dual i) k l : ℝ) * d l)
      (fun l _ => mul_nonneg (Nat.cast_nonneg _) (hd.positive l).le) (Finset.mem_univ j)
  rw [hd.fpDim_eq]
  apply le_of_mul_le_mul_right _ (hd.positive j)
  calc
    (∑ k, (t i j k : ℝ)^2) * d j = ∑ k, (t i j k : ℝ) * ((t i j k : ℝ) * d j) := by
      simp only [Finset.sum_mul, pow_two, mul_assoc]
    _ ≤ ∑ k, (t i j k : ℝ) * (d i * d k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bound k) (Nat.cast_nonneg _)
    _ = d i ^ 2 * d j := by
      simp_rw [mul_left_comm (t i j _ : ℝ) (d i), ← Finset.mul_sum, ← hd.map_mul]
      ring

/-- Lemma 2.1. Each tensor multiplicity is at most the FP dimension of its
left input. The proof applies in every rank. -/
theorem Laws.coefficient_le_fpDim (h : t.Laws u dual) (i j k : Fin n) :
    (t i j k : ℝ) ≤ t.fpDim i := by
  have single := Finset.single_le_sum (f := fun k => (t i j k : ℝ)^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  have bound := single.trans (h.fusion_row_norm_le i j)
  nlinarith only [bound, t.fpDim_nonneg i, Nat.cast_nonneg (α := ℝ) (t i j k)]

/-- Diagonal entries of the ordinary Casimir are at most the global FP dimension. -/
theorem Laws.casimir_diagonal_le (h : t.Laws u dual) (j : Fin n) :
    ∑ i, ∑ k, (t i j k : ℝ)^2 ≤ t.globalFPDim :=
  Finset.sum_le_sum fun i _ => h.fusion_row_norm_le i j

end CatLib.FusionTable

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
