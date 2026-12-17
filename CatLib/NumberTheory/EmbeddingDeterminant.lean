/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:02:01 +08:00
-/
module

public import CatLib.NumberTheory.CodegreeNorm
public import CatLib.LinearAlgebra.CharacterAverages
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Comparing discriminants of two tuples in the same number field -/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix IntermediateField
open scoped Matrix

/-- In a number field of degree equal to the label count, the determinants
of two embedding tables have rational ratio. Only the denominator tuple
needs to give a nonsingular table. -/
theorem embedding_table_det_ratio {K ι : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [Fintype ι] [DecidableEq ι] (degree : Module.finrank ℚ K = Fintype.card ι)
    (φ : ι → K →ₐ[ℚ] ℂ) (a d : ι → K)
    (nz : (Matrix.of (fun i j => φ i (d j))).det ≠ 0) :
    ∃ q : ℚ, (Matrix.of (fun i j => φ i (a j))).det /
      (Matrix.of (fun i j => φ i (d j))).det = (q : ℂ) := by
  let b := (Module.finBasisOfFinrankEq ℚ K degree).reindex (Fintype.equivFin ι).symm
  let B : Matrix ι ι ℂ := Matrix.of fun i j => φ i (b j)
  have factor (x : ι → K) : ∃ r : ℚ, (Matrix.of (fun i j => φ i (x j))).det = B.det * (r : ℂ) := by
    let U : Matrix ι ι ℚ := Matrix.of fun k j => b.repr (x j) k
    have mat : Matrix.of (fun i j => φ i (x j)) = B * U.map (Rat.castHom ℂ) := by
      ext i j
      have eq := congrArg (φ i) (b.sum_repr (x j))
      simpa [Matrix.mul_apply,B,U,Algebra.smul_def,mul_comm] using eq.symm
    exact ⟨U.det,by rw [mat,Matrix.det_mul]; exact congrArg (B.det * ·) ((Rat.castHom ℂ).map_det U).symm⟩
  obtain ⟨s,hs⟩ := factor a
  obtain ⟨r,hr⟩ := factor d
  rw [hr] at nz
  exact ⟨s/r,by rw [hs,hr,Rat.cast_div,mul_div_mul_left _ _ (left_ne_zero_of_mul nz)]⟩

/-- For two tuples in a common number field, the determinants of their
embedding matrices differ by a rational scalar if the denominator matrix
is nonsingular. Express both tuples in the same rational basis. -/
theorem embedding_determinants_ratio {n : ℕ} (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (degree : Module.finrank ℚ K = n)
    (τ : Fin n → (ℂ ≃ₐ[ℚ] ℂ)) (a d : Fin n → ℂ)
    (ha : ∀ i, a i ∈ K) (hd : ∀ i, d i ∈ K)
    (nz : (Matrix.of (fun i j => τ i (d j))).det ≠ 0) :
    ∃ q : ℚ, (Matrix.of (fun i j => τ i (a j))).det /
      (Matrix.of (fun i j => τ i (d j))).det = (q : ℂ) := by
  exact embedding_table_det_ratio (degree.trans (Fintype.card_fin n).symm)
    (fun i => (τ i).toAlgHom.comp K.val) (fun i => ⟨a i, ha i⟩) (fun i => ⟨d i, hd i⟩) nz

/-- A square of a rational number that is an algebraic integer in ℂ
is the square of an ordinary integer. -/
theorem integral_rational_square {z : ℂ} (q : ℚ) (square : z = (q : ℂ)^2)
    (integral : IsIntegral ℤ z) : ∃ m : ℤ, z = (m : ℂ)^2 := by
  have qi : IsIntegral ℤ (q^2) := (isIntegral_algebraMap_iff (B := ℂ)).mp (by
    simpa [square] using integral)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (qi.of_pow (by decide : 0 < 2))
  change (m : ℚ) = q at hm
  exact ⟨m,by simp [square,← hm]⟩

section CharacterTables
variable {K ι : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [Fintype ι] [DecidableEq ι]
    (φ : ι → K →ₐ[ℚ] ℂ)
local notation "table" x => Matrix.of (fun i j => φ i (x j))

omit [FiniteDimensional ℚ K] in
/-- A complete table of distinct embeddings of a character of an integral
symmetric multiplication table has squared determinant equal to its codegree product. -/
theorem embedding_character_det_sq (t : ι → ι → ι → ℤ) (a : ι → K)
    (symm : ∀ i j k, t i j k = t i k j)
    (mult : ∀ i j, a i * a j = ∑ k, (t i j k : K) * a k)
    (distinct : Function.Injective (fun i j => φ i (a j))) :
    (table a).det ^ 2 = ∏ i, φ i (∑ j, a j ^ 2) := by
  have gram := symmetric_character_gram (fun i j k => (t i j k : ℂ))
    (fun i j k => congrArg Int.cast (symm i j k)) (table a)
    (fun i j k => by simpa using congrArg (φ i) (mult j k)) distinct
  simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,←pow_two,
    Matrix.of_apply,map_sum,map_pow] using congrArg Matrix.det gram

/-- The discriminant of any tuple divided by the codegree product of a
complete denominator table is a rational square. This also applies to the
power tuple, whose embedding determinant is a Vandermonde determinant. -/
theorem embedding_discriminant_ratio_square (degree : Module.finrank ℚ K = Fintype.card ι)
    (a d : ι → K) (g : K) (ng : g ≠ 0)
    (den : (table d).det^2 = ∏ i, φ i g) :
    ∃ q : ℚ, (table a).det^2 / (∏ i, φ i g) = (q : ℂ)^2 := by
  have prod : ∏ i, φ i g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero _).mpr ng
  have nz : (table d).det ≠ 0 := fun z => prod (by simp [←den,z])
  obtain ⟨q,eq⟩ := embedding_table_det_ratio degree φ a d nz
  exact ⟨q,by rw [←den,←div_pow,eq]⟩

/-- Two complete character tables with the same bilinear pairing on label
coordinates give a square norm ratio. In particular the pairing may be
the permutation matrix for duality, even when some labels are not self-dual. -/
theorem codegree_norm_ratio_of_common_gram (e : ι ≃ (K →ₐ[ℚ] ℂ))
    (degree : Module.finrank ℚ K = Fintype.card ι) (a d : ι → K) (f g : K) (ng : g ≠ 0)
    (P : Matrix ι ι ℂ)
    (ha : let A := Matrix.of fun i j => e i (a j)
          A * P * A.transpose = diagonal fun i => e i f)
    (hd : let B := Matrix.of fun i j => e i (d j)
          B * P * B.transpose = diagonal fun i => e i g) :
    ∃ q : ℚ, Algebra.norm ℚ (f/g) = q^2 := by
  classical
  let A := Matrix.of fun i j => e i (a j)
  let B := Matrix.of fun i j => e i (d j)
  have detA : A.det^2 * P.det = ∏ i, e i f := by
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,pow_two,mul_right_comm] using
      congrArg Matrix.det ha
  have detB : B.det^2 * P.det = ∏ i, e i g := by
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,pow_two,mul_right_comm] using
      congrArg Matrix.det hd
  have nonzero : B.det^2 * P.det ≠ 0 :=
    detB.trans_ne (Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero _).mpr ng)
  obtain ⟨q,eq⟩ := embedding_table_det_ratio degree (fun i => e i) a d
    (fun z => nonzero (by simp [show B.det = 0 from z]))
  have norm := (Algebra.norm_eq_prod_embeddings ℚ ℂ (f/g)).trans (e.prod_comp _).symm
  change ((Algebra.norm ℚ (f/g) : ℚ) : ℂ) = ∏ i, e i (f/g) at norm
  simp only [map_div₀,Finset.prod_div_distrib] at norm
  rw [←detA,←detB,mul_div_mul_right _ _ (right_ne_zero_of_mul nonzero),←div_pow,eq] at norm
  exact ⟨q,by exact_mod_cast norm⟩

/-- Two complete embedding tables whose Gram determinants give their
codegrees have a square ratio of field norms. -/
theorem codegree_norm_ratio_rational_square (e : ι ≃ (K →ₐ[ℚ] ℂ))
    (degree : Module.finrank ℚ K = Fintype.card ι) (a d : ι → K) (f g : K) (ng : g ≠ 0)
    (num : (Matrix.of (fun i j => e i (a j))).det^2 = ∏ i, e i f)
    (den : (Matrix.of (fun i j => e i (d j))).det^2 = ∏ i, e i g) :
    ∃ q : ℚ, Algebra.norm ℚ (f/g) = q^2 := by
  classical
  obtain ⟨q,eq⟩ := embedding_discriminant_ratio_square (fun i => e i) degree a d g ng den
  have norm : ((Algebra.norm ℚ (f/g) : ℚ) : ℂ) = ∏ i, e i (f/g) :=
    (Algebra.norm_eq_prod_embeddings ℚ ℂ (f/g)).trans (e.prod_comp _).symm
  simp only [map_div₀,Finset.prod_div_distrib] at norm
  rw [num] at eq
  exact ⟨q,by exact_mod_cast norm.trans eq⟩

/-- An integral norm ratio is the square of an integer. -/
theorem codegree_norm_ratio_integer_square (e : ι ≃ (K →ₐ[ℚ] ℂ))
    (degree : Module.finrank ℚ K = Fintype.card ι) (a d : ι → K) (f g : K) (ng : g ≠ 0)
    (num : (Matrix.of (fun i j => e i (a j))).det^2 = ∏ i, e i f)
    (den : (Matrix.of (fun i j => e i (d j))).det^2 = ∏ i, e i g)
    (int : IsIntegral ℤ (Algebra.norm ℚ (f/g))) : ∃ m : ℤ, Algebra.norm ℚ (f/g) = (m : ℚ)^2 := by
  obtain ⟨q,eq⟩ := codegree_norm_ratio_rational_square e degree a d f g ng num den
  have h : IsIntegral ℤ (q^2) := eq ▸ int
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h.of_pow (by decide : 0 < 2))
  exact ⟨m,eq.trans (congrArg (·^2) hm.symm)⟩

end CharacterTables
end CatLib
