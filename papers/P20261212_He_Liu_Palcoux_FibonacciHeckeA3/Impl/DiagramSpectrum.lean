/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.DiagramExtension

/-! # The regular column of the diagram extension from its spectrum

The allowed nonzero entries are tested against the five eigenvalues in
the source Hecke category. The rational vacuum equation and the squared
norm force all entries simultaneously. The only residual ambiguity in
the equality case is excluded by reserving the contribution of the
forced degree-one and degree-three labels to the norm.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Diagram
open scoped Classical goldenRatio
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def weight (i : Fin 74) : ℝ := (vacuum i).1 + (vacuum i).2 * Real.sqrt 5

theorem weight_pos (i : Fin 74) : 0 < weight i := by
  have keys : ∀ j : Fin 74,
      let a := (vacuum j).1
      let b := (vacuum j).2
      (0 ≤ b ∧ 0 ≤ a + 2*b ∧ (0 < b ∨ 0 < a)) ∨ (b < 0 ∧ 0 ≤ 4*a + 9*b) := by decide +kernel
  let a := (vacuum i).1
  let b := (vacuum i).2
  change 0 < (a : ℝ) + b * Real.sqrt 5
  rcases keys i with ⟨pos,lt,one⟩ | ⟨neg,le⟩
  · have hp : (0 : ℝ) ≤ b := by exact_mod_cast (show 0 ≤ b from pos)
    have hl : (0 : ℝ) ≤ a + 2*(b : ℝ) := by exact_mod_cast (show 0 ≤ a + 2*b from lt)
    have sq : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rcases (show 0 < b ∨ 0 < a from one) with g | g
    · have : (0 : ℝ) < b := by exact_mod_cast g
      nlinarith
    · have : (0 : ℝ) < a := by exact_mod_cast g
      nlinarith
  · have hn : (b : ℝ) < 0 := by exact_mod_cast (show b < 0 from neg)
    have he : (0 : ℝ) ≤ 4*a + 9*(b : ℝ) := by exact_mod_cast (show 0 ≤ 4*a + 9*b from le)
    have sq : Real.sqrt 5 < 9/4 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
    nlinarith

/-- Comparison of eigenvalues in the basis (1, φ). -/
private def test (i : Fin 74) (n : ℕ) (j : Fin 7) : Prop :=
  let x := scaledSKey 0 j
  let y := vacuum i
  let m := candidate 0 0 (twistOne j)
  m ≠ 0 ∧ (n : ℤ) * x.1 = (m : ℤ) * (y.1 - y.2) ∧ (n : ℤ) * x.2 = m * (2 * y.2)

private instance (i : Fin 74) (n : ℕ) (j : Fin 7) : Decidable (test i n j) := by
  unfold test; infer_instance

private theorem test_of_eq (i : Fin 74) (n : ℕ) (j : Fin 7)
    (hn : candidate 0 0 (twistOne j) ≠ 0)
    (e : n * scaledS 0 j = candidate 0 0 (twistOne j) * weight i) : test i n j := by
  refine ⟨hn,GoldenRatio.coeff ?_⟩
  unfold scaledS weight at e
  rw [show Real.sqrt 5 = 2 * φ - 1 by unfold Real.goldenRatio; ring] at e
  push_cast
  linear_combination e

private def score (i : Fin 74) (n : ℕ) : ℤ :=
  2 * (vacuum i).1 * n - 3 * (n * n : ℤ)

private def reserve (i : Fin 74) : ℤ :=
  if regular i = 2 then 0 else (regular i : ℤ) * regular i

private def valid (i : Fin 74) (n : ℕ) : Prop :=
  score i n ≤ score i (regular i) ∧
  (score i n = score i (regular i) → reserve i ≤ (n : ℤ)*n ∧
    ((n : ℤ)*n - reserve i ≤ 8 → n ≤ regular i))

private instance (i : Fin 74) (n : ℕ) : Decidable (valid i n) := by
  unfold valid; infer_instance

private def guess (i : Fin 74) (j : Fin 7) : ℕ :=
  ((candidate 0 0 (twistOne j) * ((vacuum i).1 - (vacuum i).2) : ℤ) /
    (scaledSKey 0 j).1).toNat

private theorem guess_eq (i : Fin 74) (n : ℕ) (j : Fin 7) (q : test i n j) :
    guess i j = n := by
  have pos : (scaledSKey 0 j).1 ≠ 0 := (show ∀ k, (scaledSKey 0 k).1 ≠ 0 by decide) j
  unfold guess
  rw [← q.2.1,Int.mul_ediv_cancel _ pos,Int.toNat_natCast]

private theorem allowed : ∀ i, valid i 0 ∧ (exponent i = 0 →
    ∀ j : Fin 7, guess i j < 7 → test i (guess i j) j → valid i (guess i j)) := by
  decide +kernel

private theorem totals :
    (∑ i, score i (regular i)) = 96 ∧ (∑ i, reserve i) = 40 ∧
      (∑ i, (regular i : ℤ) * regular i) = 48 := by decide +kernel

/-- An induction vector with the indicated spectral data is the regular
column of the diagram extension. -/
theorem induction_of_spectrum (v : Fin 74 → ℕ)
    (norm : ∑ i, v i * v i = 48)
    (fix : ∑ i, weight i * v i = 120)
    (supp : ∀ i, v i ≠ 0 → exponent i = 0)
    (spec : ∀ i, v i ≠ 0 → ∃ j : Fin 7, candidate 0 0 (twistOne j) ≠ 0 ∧
      v i * scaledS 0 j = candidate 0 0 (twistOne j) * weight i) :
    ∀ i, v i = regular i := by
  have sq : ∑ i, (v i : ℤ)*v i = 48 := by exact_mod_cast norm
  have check (i : Fin 74) : valid i (v i) := by
    by_cases z : v i = 0
    · rw [z]; exact (allowed i).1
    obtain ⟨j,hj,eq⟩ := spec i z
    have hi : v i < 7 := by
      have h := (Finset.single_le_sum (f := fun j => v j * v j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq norm
      nlinarith only [h]
    have t := test_of_eq i _ j hj eq
    have a := (allowed i).2 (supp i z) j
    rw [guess_eq i _ j t] at a
    exact a hi t
  have mass : ∑ i, (vacuum i).1 * (v i : ℤ) = 120 := by
    let a := ∑ i, (vacuum i).1 * (v i : ℤ)
    let b := ∑ i, (vacuum i).2 * (v i : ℤ)
    have e : (a : ℝ) + b * Real.sqrt 5 = 120 := by
      rw [← fix]
      simp only [a,b,weight,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
        Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [show Real.sqrt 5 = 2 * φ - 1 by unfold Real.goldenRatio; ring] at e
    have q := GoldenRatio.coeff (a := a-b) (b := 2*b) (c := 120) (d := 0)
      (by push_cast; linarith)
    change a = 120
    omega
  have tot : ∑ i, score i (v i) = 96 := by
    simp only [score,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,mass,sq]
    decide
  have sat (i) := (check i).2 ((Finset.sum_eq_sum_iff_of_le
    (fun j _ => (check j).1)).mp (tot.trans totals.1.symm) i (Finset.mem_univ _))
  have hi (i) : v i ≤ regular i := by
    apply (sat i).2
    have q := Finset.single_le_sum (f := fun j => (v j : ℤ)*v j - reserve j)
      (fun j _ => sub_nonneg.mpr (sat j).1) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,sq,totals.2.1] at q
    exact q
  have le (i) : (v i : ℤ)*v i ≤ (regular i : ℤ)*regular i := by
    exact_mod_cast Nat.mul_le_mul (hi i) (hi i)
  intro i
  have := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp
    (sq.trans totals.2.2.symm) i (Finset.mem_univ _)
  have t : v i * v i = regular i * regular i := by exact_mod_cast this
  nlinarith only [t]

end CatLib.MoritaClassification.Diagram
