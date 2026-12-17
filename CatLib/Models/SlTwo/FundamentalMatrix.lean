/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:52:34 +08:00
-/
module

public import CatLib.Models.SlTwo.FundamentalPhase
public import CatLib.Models.SlTwo.RacahFundamentalPaths

/-! # The two-channel fundamental hexagon

Factoring the two middle phases reduces the fundamental hexagon to an identity
of two-by-two matrices. The entries are defined on the whole square, so the
calculation also applies when one of the intermediate labels is absent.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

variable {k a b d i j p s t r : ℕ}

theorem FundamentalFrame.turn (f : FundamentalFrame k a b d p s t r) : FundamentalFrame k d a b p r s t := by
  obtain ⟨_, _, _, _, _⟩ := f
  constructor <;> omega

theorem FundamentalFrame.swap (f : FundamentalFrame k a b d p s t r) : FundamentalFrame k b a d p t s r := by
  obtain ⟨_, _, _, _, _⟩ := f
  constructor <;> omega

theorem FundamentalFrame.transpose (f : FundamentalFrame k a b d p s t r) : FundamentalFrame k a d b p s r t := by
  obtain ⟨_, _, _, _, _⟩ := f
  constructor <;> omega

/-- Square root of the symmetric quantum integer, as a real scalar in `ℂ`. -/
def qRoot (k n : ℕ) : ℂ := Real.sqrt (qNumber k n)

theorem qRoot_sq {n : ℕ} (h : n ≤ k+2) : qRoot k n ^ 2 = (qNumber k n : ℂ) := by
  rw [qRoot, ← Complex.ofReal_pow, Real.sq_sqrt (qNumber_nonneg k n h)]

theorem qRoot_ne_zero {n : ℕ} (h : n ≤ k) : qRoot k (n+1) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (qNumber_pos _ _ (by omega) (by omega)))

theorem FundamentalFrame.diagonal (f : FundamentalFrame k a b d p s t r) :
    (fundamentalDiagonal k a b d : ℂ) =
      qRoot k t * qRoot k r / (qRoot k (b+1) * qRoot k (d+1)) := by
  obtain ⟨_, _, _, _, _⟩ := f
  dsimp only [fundamentalDiagonal, qRoot]
  rw [show (a+b+d+1)/2-b = t by omega, show (a+b+d+1)/2-d = r by omega,
    Real.sqrt_div (mul_nonneg (qNumber_nonneg _ _ (by omega)) (qNumber_nonneg _ _ (by omega))),
    Real.sqrt_mul (qNumber_nonneg _ _ (by omega)), Real.sqrt_mul (qNumber_nonneg _ _ (by omega))]
  push_cast
  rfl

theorem FundamentalFrame.off (f : FundamentalFrame k a b d p s t r) :
    (fundamentalOff k a b d : ℂ) =
      qRoot k s * qRoot k (p+1) / (qRoot k (b+1) * qRoot k (d+1)) := by
  obtain ⟨_, _, _, _, _⟩ := f
  dsimp only [fundamentalOff, qRoot]
  rw [show (a+b+d+1)/2 = p by omega, show p-a = s by omega,
    Real.sqrt_div (mul_nonneg (qNumber_nonneg _ _ (by omega)) (qNumber_nonneg _ _ (by omega))),
    Real.sqrt_mul (qNumber_nonneg _ _ (by omega)), Real.sqrt_mul (qNumber_nonneg _ _ (by omega))]
  push_cast
  rfl

/-- Multiplication of the two fundamental matrices, after factoring out
the common upper crossing. The four cases use the two quantum addition laws. -/
theorem FundamentalFrame.matrix (f : FundamentalFrame k a b d p s t r) (ha : a ≤ k) (hb : b ≤ k) (hd : d ≤ k)
    (i j : ℕ) :
    -qPhase k (b+1) * (fundamentalLower k a d b i * fundamentalLower k d a b j) +
      fundamentalUpper k a d b i * fundamentalUpper k d a b j =
      fundamentalEntry k b a d i j * relativePhase k p s t r (i < d) (j < a) := by
  have hA := qRoot_ne_zero ha
  have hB := qRoot_ne_zero hb
  have hD := qRoot_ne_zero hd
  have hP : b+1+t = p+1 := by have := f.P; have := f.B; omega
  have hS : s+r = b+1 := f.B.symm
  have hs : s ≤ k+2 := by omega
  have ht : t ≤ k+2 := by have := f.bound; omega
  have hr : r ≤ k+2 := by omega
  have hp : p+1 ≤ k+2 := by have := f.bound; omega
  simp only [fundamentalLower, fundamentalUpper, fundamentalEntry, relativePhase,
    f.transpose.diagonal, f.transpose.off,
    f.turn.diagonal, f.turn.off, f.swap.diagonal, f.swap.off]
  by_cases hi : i < d <;> by_cases hj : j < a <;> simp only [hi, hj, ite_true, ite_false] <;>
    field_simp [qPhase_ne_zero]
  · have h := qNumber_phase_add k (b+1) t
    rw [hP, ← qRoot_sq hp, ← qRoot_sq ht, ← qRoot_sq (show b+1 ≤ k+2 by omega)] at h
    field_simp [qPhase_ne_zero] at h
    linear_combination qRoot k s * qRoot k r * h
  · have h := qNumber_mul_phase k s r
    rw [hS, ← qRoot_sq hs, ← qRoot_sq hr, ← qRoot_sq (show b+1 ≤ k+2 by omega)] at h
    linear_combination -qRoot k t * qRoot k (p+1) * h
  · have h := qNumber_mul_phase k r s
    rw [Nat.add_comm r s, hS, ← qRoot_sq hs, ← qRoot_sq hr,
      ← qRoot_sq (show b+1 ≤ k+2 by omega)] at h
    linear_combination -qRoot k t * qRoot k (p+1) * h
  · have h := qNumber_mul_phase k t (b+1)
    rw [Nat.add_comm t, hP, ← qRoot_sq hp, ← qRoot_sq ht,
      ← qRoot_sq (show b+1 ≤ k+2 by omega)] at h
    linear_combination -qRoot k s * qRoot k r * h

/-- Every admissible left tree determines the three integral lengths of a frame. -/
theorem exists_frame {a b d i : Weight k} (hk : 1 ≤ k) (hab : (channels k).allows a b i)
    (hi : (channels k).allows i ⟨1, by omega⟩ d) :
    ∃ p s t r, FundamentalFrame k a b d p s t r := by
  rw [allows_one_iff hk] at hi
  rw [allows_iff, fusion_eq_one_iff] at hab
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hab
  let p := (a.val + b.val + d.val + 1) / 2
  exact ⟨p, p-a.val, p-b.val, p-d.val, by unfold p; constructor <;> omega⟩

/-- Sum a pair of neighbor contributions on the finite alcove. Contributions
whose formal indices fall outside the alcove must vanish. -/
theorem sum_neighbors {K : Type*} [AddCommMonoid K] (b : Weight k) (L U : K)
    (hl : L ≠ 0 → 0 < b.val) (hu : U ≠ 0 → b.val < k) :
    ∑ l : Weight k, ((if l.val+1 = b.val then L else 0) +
      (if l.val = b.val+1 then U else 0)) = L + U := by
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : L = 0
    · simp [h]
    have hb := hl h
    let j : Weight k := ⟨b.val-1, by omega⟩
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left (by dsimp [j]; omega)
    · intro l _ hj
      exact ite_eq_right (fun e ↦ hj (Fin.ext (by dsimp [j]; omega)))
    · simp
  · by_cases h : U = 0
    · simp [h]
    have hb := hu h
    let j : Weight k := ⟨b.val+1, by omega⟩
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left rfl
    · intro l _ hj
      exact ite_eq_right (fun e ↦ hj (Fin.ext e))
    · simp

end CatLib.SlTwo.Racah
