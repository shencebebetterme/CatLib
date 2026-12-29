/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:42:56 +08:00
-/
module

public import CatLib.Classification.RankFour.CharacterSpectrum
public import CatLib.LinearAlgebra.CharacterAverages
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # The full real character table of a self-dual rank-four ring -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open Matrix Module.End
open scoped Classical Matrix

/-- All four real characters, with the specified character in the first
row. Invertibility permits direct calculations of multiplicities and traces. -/
structure RealCharacterFrame (P : Parameters) (d : Fin 4 → ℝ) where
  row : Matrix (Fin 4) (Fin 4) ℝ
  character : ∀ i, P.IsCharacter (row i)
  first : row 0=d
  independent : IsUnit row

/-- Simultaneous diagonalization of the symmetric multiplication matrices
gives all four rows, even if some formal codegrees coincide. -/
theorem exists_realCharacterFrame (P : Parameters) (assoc : Associative P.tensor)
    (d : Fin 4 → ℝ) (hd : P.IsCharacter d) : Nonempty (P.RealCharacterFrame d) := by
  let A (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := .of (fun j k => (P.tensor i j k:ℝ))
  let T (i : Fin 4) := (A i).toEuclideanLin
  have sym (i j k) : P.tensor i j k=P.tensor i k j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have swap (i j k) : P.tensor i j k=P.tensor j i k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have herm (i) : (T i).IsSymmetric := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ext j k
    simp [A,Matrix.conjTranspose_apply,sym i k j]
  have comm (i j) : Commute (T i) (T j) := by
    apply (Commute.map _ (Matrix.toLpLinAlgEquiv 2).toAlgHom)
    change A i*A j=A j*A i
    ext l k
    simp only [A,Matrix.mul_apply,Matrix.of_apply]
    have h := assoc i l j k
    change (∑ w,P.tensor i l w*P.tensor w j k)=(∑ w,P.tensor l j w*P.tensor i w k) at h
    simp_rw [swap l j,fun w => swap w j k] at h
    exact_mod_cast h
  let E := EuclideanSpace ℝ (Fin 4)
  let U : Set E := {w | P.IsCharacter (fun i => w i)}
  have span : Submodule.span ℝ U=⊤ := by
    apply top_unique
    rw [←LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute herm (fun i j _ => comm i j)]
    refine iSup_le (fun a w hw => ?_)
    by_cases wz : w=0
    · simp [wz]
    have ev i : T i w=a i • w := mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw i)
    have entry i j : ∑ k,(P.tensor i j k:ℝ)*w k=a i*w j :=
      congrArg (fun v : E => v j) (ev i)
    have unitrow (i k : Fin 4) : P.tensor i 0 k=if i=k then 1 else 0 := by
      fin_cases i <;> fin_cases k <;> rfl
    have coord (i) : w i=a i*w 0 := by simpa [unitrow] using entry i 0
    have un : w 0≠0 := by intro h; exact wz (by ext i; simp [coord i,h])
    have ischar : P.IsCharacter a := by
      constructor
      · exact mul_right_cancel₀ un (by rw [one_mul]; exact (coord 0).symm)
      · intro i j
        apply mul_right_cancel₀ un
        calc
          a i*a j*w 0 = a i*w j := by rw [mul_assoc,←coord]
          _ = ∑ k,(P.tensor i j k:ℝ)*w k := (entry i j).symm
          _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc,←coord]
    have member : WithLp.toLp 2 a∈U := ischar
    have rewrite : w=(w 0) • WithLp.toLp 2 a := by ext i; exact (coord i).trans (mul_comm ..)
    exact rewrite ▸ Submodule.smul_mem _ _ (Submodule.subset_span member)
  obtain ⟨v,hv,-,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ U
  have card : Module.finrank ℝ (Submodule.span ℝ U)=4 := by rw [span,finrank_top]; simp [E]
  let f := (finCongr card).symm
  let R : Matrix (Fin 4) (Fin 4) ℝ := fun i j => v (f i) j
  have rows i : P.IsCharacter (R i) := hv (f i)
  have lin : LinearIndependent ℝ R.row := by
    exact ((ind.comp f f.injective).map' (WithLp.linearEquiv 2 ℝ _).toLinearMap
      (LinearEquiv.ker _))
  have invert : IsUnit R := linearIndependent_row_iff_isUnit.mp lin
  obtain ⟨i,hi⟩ : ∃ i,R i=d := by
    by_contra! none
    have ort : R *ᵥ d = 0 := by
      ext i
      exact symmetric_table_characters_orthogonal (fun i j k => (P.tensor i j k:ℝ))
        (fun i j k => by rw [sym i j k]) (rows i).2 hd.2 (none i)
    have zero := (mulVec_injective_iff_isUnit.mpr invert) (ort.trans (mulVec_zero _).symm)
    have h := congrFun zero 0
    rw [hd.1] at h
    exact one_ne_zero h
  let s := Equiv.swap 0 i
  exact ⟨⟨fun k => R (s k),fun k => rows _,by simpa [s] using hi,
    linearIndependent_row_iff_isUnit.mp (lin.comp s s.injective)⟩⟩

namespace RealCharacterFrame

variable {P : Parameters} {d : Fin 4 → ℝ} (R : RealCharacterFrame P d)

/-- Formal codegree, computed from a real character row. -/
def degree (a : Fin 4) : ℝ := ∑ i, R.row a i ^ 2

theorem degree_pos (a : Fin 4) : 0 < R.degree a := by
  have un := (R.character a).1
  apply Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨0,Finset.mem_univ _,?_⟩
  rw [un]
  norm_num

theorem row_orthogonal {a b : Fin 4} (ab : a ≠ b) : R.row a ⬝ᵥ R.row b = 0 := by
  apply symmetric_table_characters_orthogonal (fun i j k => (P.tensor i j k : ℝ))
    (fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl)
    (R.character a).2 (R.character b).2
  exact (linearIndependent_row_iff_isUnit.mpr R.independent).injective.ne ab

/-- The inverse character table gives the weighted inner products of columns. -/
theorem column_pair (i k : Fin 4) :
    (∑ a, R.row a i * R.row a k / R.degree a) = if i=k then 1 else 0 := by
  let B := R.row.transpose * diagonal (fun a => (R.degree a)⁻¹)
  have hb (j a : Fin 4) : B j a = R.row a j * (R.degree a)⁻¹ := Matrix.mul_diagonal _ _ _ _
  have inv : R.row * B = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [hb,←mul_assoc]
    rw [←Finset.sum_mul]
    change (R.row a ⬝ᵥ R.row b) * _ = _
    by_cases ab : a = b
    · subst b
      have eq : R.row a ⬝ᵥ R.row a=R.degree a := by simp [dotProduct,degree,sq]
      simp [eq,(R.degree_pos a).ne']
    · rw [R.row_orthogonal ab]
      simp [ab]
  have eq := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i k) (mul_eq_one_comm.mp inv)
  simpa [Matrix.mul_apply,hb,div_eq_mul_inv,Matrix.one_apply,mul_right_comm] using eq

/-- The spectral formula for every fusion coefficient, including the diagonal
coefficient in the third indicator estimate. -/
theorem fusion_coefficient (i j k : Fin 4) :
    (∑ a, R.row a i * R.row a j * R.row a k / R.degree a) = (P.tensor i j k : ℝ) := by
  calc
    _ = ∑ a, ∑ l, (P.tensor i j l : ℝ) * (R.row a l * R.row a k / R.degree a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(R.character a).2,Finset.sum_mul,Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l, (P.tensor i j l : ℝ) * (∑ a, R.row a l * R.row a k / R.degree a) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [R.column_pair]

/-- A bound on the degree gives a bound on all the character values. -/
theorem entry_abs_lt (a i : Fin 4) {t : ℝ} (tp : 0 < t) (h : R.degree a < t^2) :
    |R.row a i| < t := by
  have le : R.row a i ^ 2 ≤ R.degree a :=
    Finset.single_le_sum (fun j _ => sq_nonneg (R.row a j)) (Finset.mem_univ i)
  exact abs_lt_of_sq_lt_sq (le.trans_lt h) tp.le

/-- A non-Perron codegree less than four bounds every entry of the row by two. -/
theorem entry_lt_two (a i : Fin 4) (h : R.degree a < 4) : |R.row a i| < 2 :=
  R.entry_abs_lt a i (by norm_num) (by norm_num; exact h)

/-- An upper bound for the diagonal coefficient using the remaining three rows. -/
theorem diagonal_upper_of_bound (i : Fin 4) {t : ℝ} (tpos : 0 < t)
    (small : ∀ a ≠ 0, R.degree a < t^2) :
    (P.tensor i i i : ℝ) ≤ d i ^ 3 / R.degree 0 + t*(1-d i ^ 2 / R.degree 0) := by
  have term (a : Fin 4) (ha : a ≠ 0) :
      R.row a i * R.row a i * R.row a i / R.degree a ≤
        t*(R.row a i * R.row a i / R.degree a) := by
    have ax := (abs_lt.mp (R.entry_abs_lt a i tpos (small a ha))).2
    rw [←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (R.degree_pos a)).mpr
    nlinarith only [mul_nonneg (sq_nonneg (R.row a i)) (sub_nonneg.mpr ax.le)]
  have bound := Finset.sum_le_sum (s:=Finset.univ.erase 0) (fun a ha => term a (Finset.ne_of_mem_erase ha))
  have total := R.column_pair i i
  have cubic := R.fusion_coefficient i i i
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ 0),R.first] at total cubic
  rw [←Finset.mul_sum] at bound
  simp only [ite_true] at total
  simp only [pow_succ,pow_zero,one_mul]
  linarith only [bound,congrArg (t * ·) total,cubic]

theorem diagonal_upper (i : Fin 4) (small : ∀ a ≠ 0, R.degree a < 4) :
    (P.tensor i i i : ℝ) ≤ d i ^ 3 / R.degree 0 + 2*(1-d i ^ 2 / R.degree 0) :=
  R.diagonal_upper_of_bound i (by norm_num) (by norm_num; exact small)

/-- Diagonalizing multiplication by any basis element using the same frame. -/
theorem diagonalizes (i : Fin 4) :
    R.row * (Matrix.of (fun k l => (P.tensor i k l : ℝ))) =
      diagonal (fun a => R.row a i) * R.row := by
  ext a j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, (R.character a).2]
  apply Finset.sum_congr rfl
  intro k _
  have sym : P.tensor i k j = P.tensor i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  simp [sym,mul_comm]

theorem determinant_integral (i : Fin 4) : ∃ n : ℤ, (n : ℝ) = ∏ a, R.row a i := by
  let N : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (fun k l => P.tensor i k l)
  refine ⟨N.det,?_⟩
  have h := congrArg Matrix.det (R.diagonalizes i)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm _ R.row.det] at h
  have h' := mul_left_cancel₀ (R.row.isUnit_iff_isUnit_det.mp R.independent).ne_zero h
  exact ((Int.castRingHom ℝ).map_det N).trans h'

theorem trace_eq_sum (i : Fin 4) :
    (∑ k,(P.tensor i k k : ℝ)) = ∑ a, R.row a i := by
  let A := Matrix.of (fun k l => (P.tensor i k l : ℝ))
  let D := diagonal (fun a => R.row a i)
  have sim : R.row*A=D*R.row := R.diagonalizes i
  have h := congrArg (fun M => (R.row⁻¹ * M).trace) sim
  have un := R.row.isUnit_iff_isUnit_det.mp R.independent
  change (R.row⁻¹*(R.row*A)).trace=(R.row⁻¹*(D*R.row)).trace at h
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ un,one_mul,
    Matrix.trace_mul_cycle',←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ un,one_mul] at h
  exact (h.trans (Matrix.trace_diagonal _))

/-- The diagonal Casimir gives the sum of squares of character values. -/
theorem casimir_diagonal (assoc : Associative P.tensor) (i : Fin 4) :
    (P.casimir i i : ℝ) = ∑ a, R.row a i ^ 2 := by
  have e (j k : Fin 4) : P.tensor j i k = P.tensor i j k ∧ P.tensor j i k = P.tensor i k j := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> exact ⟨rfl,rfl⟩
  have u (j : Fin 4) :
      ∑ k, P.tensor i i k * P.tensor k j j = ∑ k, P.tensor j i k * P.tensor j i k := by
    rw [assoc]
    exact Finset.sum_congr rfl (fun k _ => by rw [← (e j k).1, ← (e j k).2])
  simp only [casimir,Matrix.sum_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,← u]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Int.cast_sum, Int.cast_mul, R.trace_eq_sum,
    sq, (R.character _).2]
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end RealCharacterFrame

end CatLib.RankFour.Parameters
