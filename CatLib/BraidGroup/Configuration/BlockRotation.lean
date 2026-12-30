/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:42:08 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.BlockReversal
public import CatLib.BraidGroup.Configuration.ClusterRotation

/-!
# The loop of a round interval

Following the two-half-turn calculation in constantterm/gln,
9924a353b78b2920c20fdf585ae0e302d6206451,
AnabelianGeometry/GrothendieckTeichmuller/ProfiniteGroups/ProfiniteCompletion/Part09.lean
(Apache-2.0, see LICENSES/gln), we compute the positive turn. Here both
chambers are proved directly for CatLib's base points and the word is
identified in the discrete Artin group, including the one-point case.
-/

@[expose] public section
noncomputable section
open Function Equiv Real MulOpposite
open scoped unitInterval
namespace CatLib.PlaneConfiguration

variable {n k d : ℕ}

def block (n k d : ℕ) : Set (Fin n) := {i | k ≤ i.val ∧ i.val ≤ k+d}

def center (k d : ℕ) : ℝ := k + 1 + (d : ℝ)/2

theorem block_separated (n k d : ℕ) :
    Separated (origin n).val (block n k d) (center k d) := by
  intro i hi j hj
  change ‖(i.val : ℂ) + 1 - ↑(center k d)‖ < ‖(j.val : ℂ) + 1 - ↑(center k d)‖
  have e (i : Fin n) :
      ‖(i.val : ℂ) + 1 - ↑(center k d)‖ = |(i.val : ℝ) + 1 - center k d| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [e, e, center]
  have hl : (k : ℝ) ≤ i.val := by exact_mod_cast hi.1
  have hr : (i.val : ℝ) ≤ k + (d : ℝ) := by exact_mod_cast hi.2
  refine lt_of_le_of_lt (b := (d : ℝ)/2) (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
  by_cases h : j.val < k
  · have hj' : (j.val : ℝ) < k := by exact_mod_cast h
    exact lt_abs.mpr (.inr (by linarith))
  have hj' : (k : ℝ) + d < j.val := by
    exact_mod_cast (show k+d < j.val from lt_of_not_ge fun h' => hj ⟨le_of_not_gt h,h'⟩)
  exact lt_abs.mpr (.inl (by linarith))

def swing (n k d : ℕ) (t : ℝ) : Fin n → ℂ :=
  swivel (origin n).val (block n k d) (center k d) (Complex.exp (↑(π * t) * Complex.I))

theorem continuous_swing (n k d : ℕ) : Continuous (swing n k d) :=
  continuous_swivel _ continuous_const continuous_const (by fun_prop)

theorem swing_injective (n k d : ℕ) (t : ℝ) : Injective (swing n k d t) :=
  (block_separated n k d).injective (Complex.norm_exp_ofReal_mul_I _)

@[simp] theorem swing_zero (n k d : ℕ) : swing n k d 0 = (base n).val := by
  simp only [swing,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,swivel_one]
  rfl

variable {i j : Fin n}

private theorem swing_in (t : ℝ) (hi : i ∈ block n k d) :
    swing n k d t i = ↑(center k d) + Complex.exp (↑(π * t) * Complex.I) *
      ((i.val : ℂ) + 1 - ↑(center k d)) := swivel_of_mem _ hi

private theorem swing_out (t : ℝ) (hi : i ∉ block n k d) :
    swing n k d t i = (i.val : ℂ) + 1 := swivel_of_notMem _ hi

private theorem re_in (t : ℝ) (hi : i ∈ block n k d) :
    (swing n k d t i).re = center k d + cos (π*t) * ((i.val : ℝ) + 1 - center k d) := by
  rw [swing_in _ hi,Complex.add_re,Complex.mul_re,Complex.exp_ofReal_mul_I_re]
  simp

private theorem re_bounds (t : ℝ) (hi : i ∈ block n k d) :
    (k : ℝ) + 1 ≤ (swing n k d t i).re ∧
    (swing n k d t i).re ≤ (k : ℝ) + 1 + d := by
  rw [re_in _ hi,center]
  have hl : (k : ℝ) ≤ i.val := by exact_mod_cast hi.1
  have hr : (i.val : ℝ) ≤ k + (d : ℝ) := by exact_mod_cast hi.2
  have hb := abs_le.mp (show |cos (π*t) * ((i.val : ℝ) + 1 - (k + 1 + (d : ℝ)/2))| ≤
      (d : ℝ)/2 by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
      |>.trans (abs_le.mpr ⟨by linarith,by linarith⟩))
  constructor <;> linarith

private theorem re_strict (t : ℝ) (h : i < j) (he : ¬ (i ∈ block n k d ∧ j ∈ block n k d)) :
    (swing n k d t i).re < (swing n k d t j).re := by
  by_cases hi : i ∈ block n k d
  · have hj : j ∉ block n k d := fun e => he ⟨hi,e⟩
    have h' : k+d < j.val := lt_of_not_ge fun e => hj ⟨hi.1.trans h.le,e⟩
    have hh : (k : ℝ)+d < j.val := by exact_mod_cast h'
    rw [swing_out _ hj,Complex.add_re,Complex.natCast_re,Complex.one_re]
    linarith [(re_bounds t hi).2]
  rw [swing_out _ hi,Complex.add_re,Complex.natCast_re,Complex.one_re]
  by_cases hj : j ∈ block n k d
  · have h' : i.val < k := lt_of_not_ge fun e => hi ⟨e,(show i.val ≤ j.val from h.le).trans hj.2⟩
    have hh : (i.val : ℝ) < k := by exact_mod_cast h'
    linarith [(re_bounds t hj).1]
  rw [swing_out _ hj,Complex.add_re,Complex.natCast_re,Complex.one_re]
  exact add_lt_add_left (by exact_mod_cast h) _

theorem swing_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    Admits (swing n k d t) 1 := by
  intro i j h
  change i < j at h
  by_cases he : i ∈ block n k d ∧ j ∈ block n k d
  · have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (x := π*t)
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [re_in t he.1,re_in t he.2]
    have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hc)
  exact (re_strict t h he).le

theorem swing_right (hd : k + d < n) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    Admits (swing n k d t) (reversal n k d) := by
  intro i j h
  rw [Fin.lt_def,reversal_val hd,reversal_val hd] at h
  by_cases he : i ∈ block n k d ∧ j ∈ block n k d
  · have hc := cos_nonpos_of_pi_div_two_le_of_le (x := π*t)
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [re_in t he.1,re_in t he.2]
    have hij : (j.val : ℝ) < i.val := by
      simp only [block,Set.mem_ofPred] at he
      exact_mod_cast (show j.val < i.val by split_ifs at h <;> omega)
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (by linarith) hc)
  refine (re_strict t ?_ he).le
  simp only [block,Set.mem_ofPred] at he
  rw [Fin.lt_def]
  split_ifs at h <;> omega

def swingMid (n k d : ℕ) : Unordered n where
  val := swing n k d (1/2)
  property := by
    intro i j h
    apply key_lt_iff.mpr
    by_cases he : i ∈ block n k d ∧ j ∈ block n k d
    · right
      have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
      rw [swing_in _ he.1,swing_in _ he.2,show π * (1/2) = π/2 by ring]
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,hij]
    exact .inl (re_strict _ h he)

theorem swing_next (hd : k + d < n) (t : ℝ) :
    swing n k d (t+1) = swing n k d t ∘ reversal n k d := by
  funext i
  rw [comp_apply]
  have h := reversal_val hd i
  by_cases hi : i ∈ block n k d
  · have hi' : reversal n k d i ∈ block n k d := by
      simp only [block,Set.mem_ofPred] at hi ⊢
      split_ifs at h; omega
    have hr : (reversal n k d i).val + i.val = 2*k+d := by
      simp only [block,Set.mem_ofPred] at hi
      split_ifs at h; omega
    have eq : ((reversal n k d i).val : ℂ) + i.val = 2*(k : ℂ) + d := by exact_mod_cast hr
    rw [swing_in _ hi, swing_in _ hi', mul_add π t 1,mul_one,Complex.ofReal_add,
      add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
    rw [show ((reversal n k d i).val : ℂ) = 2*(k : ℂ) + d - i.val from eq_sub_of_add_eq eq]
    unfold center
    push_cast
    ring
  have e : reversal n k d i = i := by
    apply Fin.ext
    exact h.trans (ite_eq_right hi)
  rw [e,swing_out _ hi,swing_out _ hi]

theorem swing_one (hd : k + d < n) :
    swing n k d 1 = (base n).val ∘ reversal n k d := by simpa using swing_next hd 0

def projectedHalf (hd : k + d < n) : Path (base n) (base n) where
  toFun t := project (swing n k d t)
  continuous_toFun := continuous_project ((continuous_swing n k d).comp continuous_subtype_val)
    (fun _ => swing_injective _ _ _ _)
  source' := by simp
  target' := by simp [swing_one hd]

theorem projectedHalf_class (hd : k + d < n) :
    loop (projectedHalf hd) = artinLoops n (blockHalf n k d) := by
  rw [two_chambers _ (continuous_swing n k d) (swing_injective n k d) (swingMid n k d)
    rfl (swing_zero n k d) (swing_one hd) (fun _ => swing_left) (fun _ => swing_right hd)
    (projectedHalf hd) (fun _ => rfl),reversal_inv hd,geometric_reversal hd]

/-- Forget all labels in a based motion of the standard ordered points. -/
def projectPath (p : Path (origin n).val (origin n).val) : Path (base n) (base n) :=
  (p.map continuous_sort).cast (origin n).property.symm (origin n).property.symm

theorem projectPath_turn (hd : k + d < n) :
    projectPath (turn (block_separated n k d)) =
      (projectedHalf hd).trans (projectedHalf hd) := by
  apply Path.ext
  funext t
  have e : projectPath (turn (block_separated n k d)) t =
      project (swing n k d (2 * (t : ℝ))) := by
    rw [project_eq (swing_injective _ _ _ _)]
    apply congrArg sort
    apply Subtype.ext
    change swivel _ _ _ (circuit t) = swing n k d (2 * (t : ℝ))
    unfold circuit swing
    rw [show 2 * π * (t : ℝ) = π * (2 * (t : ℝ)) by ring]
  rw [e, Path.trans_apply]
  split
  · rfl
  change _ = project (swing n k d (2 * (t : ℝ) - 1))
  rw [← project_comp (swing_injective n k d (2 * (t : ℝ) - 1)) (reversal n k d),
    ← swing_next hd, sub_add_cancel]

theorem block_turn (hd : k + d < n) :
    loop (projectPath (turn (block_separated n k d))) = artinLoops n (blockHalf n k d ^ 2) := by
  rw [projectPath_turn hd, pow_two, map_mul, ← projectedHalf_class hd]
  unfold loop
  rw [Path.Homotopic.Quotient.mk_trans]
  rfl

end CatLib.PlaneConfiguration
