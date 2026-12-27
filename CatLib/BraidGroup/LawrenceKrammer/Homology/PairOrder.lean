/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Braid/Homological/PairOrder.
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.Homology.Cover

@[expose] public section

/-!
# Ordering a pair on the Lawrence–Krammer cover

The second logarithm on the total space determines a square root of
the squared difference, hence an ordering. The second generator of the
deck group interchanges these ordered coordinates.
-/

/- Additional source: Lemmas/CatLib.DiscBraid/Homological/Rel/CoverPoint. -/
open Metric
namespace CatLib.DiscBraid

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The sum of the two points of a configuration. -/
noncomputable def PairConfig.pairSum : PairConfig P → ℂ :=
  Quotient.lift (fun w : orderedConfig P => (w.1.1 : ℂ) + (w.1.2 : ℂ))
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap, add_comm])

theorem PairConfig.continuous_pairSum : Continuous (PairConfig.pairSum P) := by
  unfold PairConfig.pairSum
  refine Continuous.quotient_lift ?_ _
  fun_prop

namespace LKCover

/-- The first point of the ordered pair under a point `(c, u, v)` of the cover: the point `x`
of the configuration `c = {x, y}` with `x - y = exp (v / 2)`. -/
noncomputable def firstPt (e : LKCover P) : ℂ :=
  (PairConfig.pairSum P e.1.1 + Complex.exp (e.1.2.2 / 2)) / 2

/-- The second point of the ordered pair under a point `(c, u, v)` of the cover: the point `y`
of the configuration `c = {x, y}` with `x - y = exp (v / 2)`. -/
noncomputable def secondPt (e : LKCover P) : ℂ :=
  (PairConfig.pairSum P e.1.1 - Complex.exp (e.1.2.2 / 2)) / 2

theorem continuous_firstPt : Continuous (firstPt P) := by
  have h : Continuous fun e : LKCover P => e.1 := continuous_subtype_val
  exact (((PairConfig.continuous_pairSum P).comp (continuous_fst.comp h)).add
    (Complex.continuous_exp.comp
      ((continuous_snd.comp (continuous_snd.comp h)).div_const 2))).div_const 2

theorem continuous_secondPt : Continuous (secondPt P) := by
  have h : Continuous fun e : LKCover P => e.1 := continuous_subtype_val
  exact (((PairConfig.continuous_pairSum P).comp (continuous_fst.comp h)).sub
    (Complex.continuous_exp.comp
      ((continuous_snd.comp (continuous_snd.comp h)).div_const 2))).div_const 2

/-- The ordered pair under a point of the cover is a representative of the configuration under
the point. -/
theorem exists_rep_firstPt (e : LKCover P) :
    ∃ w : orderedConfig P, (Quotient.mk (swapSetoid P) w : PairConfig P) = e.1.1 ∧
      firstPt P e = w.1.1 ∧ secondPt P e = w.1.2 := by
  obtain ⟨⟨c, u, v⟩, h1, h2⟩ := e
  induction c using Quotient.inductionOn with
  | _ w =>
    have h2' : Complex.exp v = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := h2
    have h3 : Complex.exp (v / 2) ^ 2 = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := by
      rw [← h2', ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · refine ⟨w, rfl, ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) + Complex.exp (v / 2)) / 2 = w.1.1
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) - Complex.exp (v / 2)) / 2 = w.1.2
        rw [h]
        ring
    · refine ⟨⟨(w.1.2, w.1.1), w.2.2.1, w.2.1, fun h' => w.2.2.2 h'.symm⟩,
        Quotient.sound (Or.inr rfl), ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) + Complex.exp (v / 2)) / 2 = w.1.2
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) - Complex.exp (v / 2)) / 2 = w.1.1
        rw [h]
        ring

/-- The difference of the two points under a point `(c, u, v)` of the cover is `exp (v / 2)`. -/
theorem firstPt_sub_secondPt (e : LKCover P) :
    firstPt P e - secondPt P e = Complex.exp (e.1.2.2 / 2) := by
  unfold firstPt secondPt
  ring

/-- The sum of the two points under a point of the cover. -/
theorem firstPt_add_secondPt (e : LKCover P) :
    firstPt P e + secondPt P e = PairConfig.pairSum P e.1.1 := by
  unfold firstPt secondPt
  ring

/-- The two points under a point of the cover are distinct. -/
theorem firstPt_ne_secondPt (e : LKCover P) : firstPt P e ≠ secondPt P e := by
  intro h
  have h1 := firstPt_sub_secondPt P e
  rw [h, sub_self] at h1
  exact Complex.exp_ne_zero _ h1.symm

/-- The first point under a point of the cover lies in the closed unit disc. -/
theorem norm_firstPt_le (e : LKCover P) : ‖firstPt P e‖ ≤ 1 := by
  obtain ⟨w, -, h, -⟩ := exists_rep_firstPt P e
  rw [h]
  exact mem_closedBall_zero_iff.1 w.1.1.2

/-- The second point under a point of the cover lies in the closed unit disc. -/
theorem norm_secondPt_le (e : LKCover P) : ‖secondPt P e‖ ≤ 1 := by
  obtain ⟨w, -, -, h⟩ := exists_rep_firstPt P e
  rw [h]
  exact mem_closedBall_zero_iff.1 w.1.2.2

/-- The first logarithm of a point of the cover is a logarithm of the product over the marked
points `p` of the differences of the two points under it with `p`. -/
theorem exp_fst (e : LKCover P) :
    Complex.exp e.1.2.1 =
      ∏ p ∈ P, ((firstPt P e - (p : ℂ)) * (secondPt P e - (p : ℂ))) := by
  obtain ⟨w, hw, h1, h2⟩ := exists_rep_firstPt P e
  rw [e.2.1, ← hw, h1, h2]
  rfl

/-- The second logarithm of a point of the cover is a logarithm of the square of the difference
of the two points under it. -/
theorem exp_snd (e : LKCover P) :
    Complex.exp e.1.2.2 = (firstPt P e - secondPt P e) ^ 2 := by
  rw [firstPt_sub_secondPt, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem firstPt_not_mem (e : LKCover P) : firstPt P e ∉ punctures P := by
  obtain ⟨w, -, h, -⟩ := exists_rep_firstPt P e
  rw [h]
  exact w.2.1

theorem secondPt_not_mem (e : LKCover P) : secondPt P e ∉ punctures P := by
  obtain ⟨w, -, -, h⟩ := exists_rep_firstPt P e
  rw [h]
  exact w.2.2.1

/-- The covering transformation `t` exchanges the two points of the ordered pair. -/
theorem firstPt_deck_t (e : LKCover P) :
    firstPt P (deck P (Multiplicative.ofAdd (0, 1)) e) = secondPt P e := by
  show (PairConfig.pairSum P e.1.1 +
      Complex.exp ((e.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) / 2)) / 2 =
    (PairConfig.pairSum P e.1.1 - Complex.exp (e.1.2.2 / 2)) / 2
  have h : (e.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) / 2 =
      e.1.2.2 / 2 + Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem secondPt_deck_t (e : LKCover P) :
    secondPt P (deck P (Multiplicative.ofAdd (0, 1)) e) = firstPt P e := by
  show (PairConfig.pairSum P e.1.1 -
      Complex.exp ((e.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) / 2)) / 2 =
    (PairConfig.pairSum P e.1.1 + Complex.exp (e.1.2.2 / 2)) / 2
  have h : (e.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) / 2 =
      e.1.2.2 / 2 + Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

end LKCover
end CatLib.DiscBraid
