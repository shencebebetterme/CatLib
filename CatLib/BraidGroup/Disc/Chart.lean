/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:20:43 +08:00
-/
module

public import CatLib.BraidGroup.Disc.Motion
public import CatLib.BraidGroup.Configuration.Strands

/-!
# Changing coordinates between the plane and the punctured disc

The affine chart matches the standard configurations. On unbounded configurations
a common radial scale factor puts every point in the disc without changing the
labelling. On the disc the composite is homotopic to the identity relative to all
labellings of the standard punctures.
-/

@[expose] public section

open Function Equiv CatLib.PlaneConfiguration
open scoped unitInterval

namespace CatLib.DiscBraid

noncomputable section

variable {n : ℕ}

def chart (n : ℕ) (z : ℂ) : ℂ := 2 * z / (n + 1 : ℂ) - 1

def unchart (n : ℕ) (z : ℂ) : ℂ := (z + 1) * (n + 1 : ℂ) / 2

@[simp] theorem chart_unchart (n : ℕ) (z : ℂ) : chart n (unchart n z) = z := by
  have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  unfold chart unchart
  field_simp
  ring

@[simp] theorem unchart_chart (n : ℕ) (z : ℂ) : unchart n (chart n z) = z := by
  have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  unfold chart unchart
  field_simp
  ring

@[simp] theorem chart_base (i : Fin n) :
    chart n ((base n).val i) = (standardCoord n i : ℂ) := by
  have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  simp [chart,base,standardCoord]
  field_simp
  ring

/-- A radius strictly between all standard punctures and the boundary. -/
def cap (n : ℕ) : ℝ := (1 + ‖(stdConf n 1).val‖) / 2

theorem cap_pos (n : ℕ) : 0 < cap n := by unfold cap; positivity

theorem cap_lt (n : ℕ) : cap n < 1 := by
  have := (pi_norm_lt_iff zero_lt_one).mpr (stdConf n 1).property.2
  unfold cap
  linarith

def shrink (q : Fin n → ℂ) : ℝ := cap n / max (cap n) ‖q‖

theorem shrink_pos (q : Fin n → ℂ) : 0 < shrink q :=
  div_pos (cap_pos n) ((cap_pos n).trans_le (le_max_left _ _))

theorem shrink_le (q : Fin n → ℂ) : shrink q ≤ 1 :=
  (div_le_one ((cap_pos n).trans_le (le_max_left _ _))).mpr (le_max_left _ _)

@[fun_prop] theorem continuous_shrink : Continuous (shrink (n := n)) :=
  continuous_const.div₀ (continuous_const.max continuous_norm) fun _ =>
    ((cap_pos n).trans_le (le_max_left _ _)).ne'

theorem shrink_perm (q : Fin n → ℂ) (p : Perm (Fin n)) : shrink (q ∘ p) = shrink q := by
  have hh : ∀ (q : Fin n → ℂ) (p : Perm (Fin n)), ‖q ∘ p‖ ≤ ‖q‖ := fun q p =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun i => norm_le_pi_norm q (p i)
  have he : ‖q ∘ p‖ = ‖q‖ := le_antisymm (hh q p) (by simpa [Function.comp_assoc] using hh (q ∘ p) p.symm)
  rw [shrink, he]
  rfl

theorem shrink_std (n : ℕ) (p : Perm (Fin n)) : shrink (stdConf n p).val = 1 := by
  rw [show (stdConf n p).val = (stdConf n 1).val ∘ p from rfl, shrink_perm]
  have h := cap_lt n
  unfold shrink cap at *
  rw [max_eq_left (by linarith), div_self (by positivity)]

theorem shrink_mk {q : Fin n → ℂ} (hq : Injective q) :
    Injective (shrink q • q) ∧ ∀ i, ‖(shrink q • q) i‖ < 1 := by
  refine ⟨fun i j hij => hq (smul_right_injective _ (shrink_pos q).ne' hij), fun i => ?_⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (shrink_pos q).le]
  refine lt_of_le_of_lt ?_ (cap_lt n)
  rw [shrink, div_mul_eq_mul_div, div_le_iff₀ ((cap_pos n).trans_le (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm q i).trans (le_max_right _ _)) (cap_pos n).le

def inDisc (x : Ordered n) : DiscConf n :=
  ⟨shrink (chart n ∘ x.val) • (chart n ∘ x.val),
    shrink_mk ((LeftInverse.injective (unchart_chart n)).comp x.property)⟩

def inPlane (x : DiscConf n) : Ordered n :=
  ⟨unchart n ∘ x.val, (LeftInverse.injective (chart_unchart n)).comp x.property.1⟩

@[fun_prop] theorem continuous_inDisc : Continuous (inDisc (n := n)) := by
  have h : Continuous fun x : Ordered n => chart n ∘ x.val := by
    apply continuous_pi
    intro i
    simp only [comp_apply, chart]
    exact ((continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).div_const _).sub continuous_const
  exact ((continuous_shrink.comp h).smul h).subtype_mk _

@[fun_prop] theorem continuous_inPlane : Continuous (inPlane (n := n)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  simp only [comp_apply, unchart]
  exact ((((continuous_apply i).comp continuous_subtype_val).add continuous_const).mul continuous_const).div_const _

theorem inDisc_relabel (x : Ordered n) (p : Perm (Fin n)) :
    (inDisc (relabel p x)).val = (inDisc x).val ∘ p := by
  change shrink ((chart n ∘ x.val) ∘ p) • ((chart n ∘ x.val) ∘ p) = _
  rw [shrink_perm]
  rfl

@[simp] theorem inDisc_inPlane (x : DiscConf n) :
    (inDisc (inPlane x)).val = shrink x.val • x.val := by
  have h : chart n ∘ (inPlane x).val = x.val := funext fun _ => chart_unchart _ _
  change shrink _ • _ = _
  rw [h]

@[simp] theorem inDisc_origin : inDisc (origin n).val = stdConf n 1 := by
  have h : chart n ∘ (origin n).val.val = (stdConf n 1).val := funext fun i => chart_base i
  apply Subtype.ext
  change shrink _ • _ = _
  rw [h, shrink_std, one_smul]

@[simp] theorem inDisc_endpoint (x : Fiber n) : inDisc x.val = stdConf n (labels x) := by
  conv => lhs; rw [← relabel_labels x]
  apply Subtype.ext
  rw [inDisc_relabel,inDisc_origin]
  rfl

theorem inPlane_std (p : Perm (Fin n)) :
    inPlane (stdConf n p) = relabel p (origin n).val := by
  apply Subtype.ext
  funext i
  change unchart n (standardCoord n (p i) : ℂ) = (base n).val (p i)
  rw [← chart_base,unchart_chart]

/-- Interpolate between the radial compression and the identity in the open disc. -/
def interpolate (s : I) (x : DiscConf n) : DiscConf n :=
  let r := (s : ℝ) + (1 - s) * shrink x.val
  ⟨r • x.val, by
    have h : 0 < r := by
      unfold r
      nlinarith [shrink_pos x.val, shrink_le x.val, s.property.1, s.property.2]
    have h' : r ≤ 1 := by
      unfold r
      nlinarith [shrink_le x.val, s.property.2]
    refine ⟨fun i j he => x.property.1 (smul_right_injective _ h.ne' he), fun i => ?_⟩
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg h.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h').trans_lt (x.property.2 i)⟩

@[simp] theorem interpolate_zero (x : DiscConf n) : interpolate 0 x = inDisc (inPlane x) := by
  apply Subtype.ext
  rw [inDisc_inPlane]
  simp [interpolate]

@[simp] theorem interpolate_one (x : DiscConf n) : interpolate 1 x = x := by
  apply Subtype.ext
  simp [interpolate]

@[simp] theorem interpolate_std (s : I) (p : Perm (Fin n)) :
    interpolate s (stdConf n p) = stdConf n p := by
  apply Subtype.ext
  simp [interpolate, shrink_std]

theorem interpolate_homotopy {p q : Perm (Fin n)} (γ : Path (stdConf n p) (stdConf n q))
    {δ : Path (stdConf n p) (stdConf n q)}
    (h : ∀ t, δ t = inDisc (inPlane (γ t))) : δ.Homotopic γ := by
  refine ⟨{
    toFun := fun x => interpolate x.1 (γ x.2)
    continuous_toFun := ?_
    map_zero_left := fun t => (interpolate_zero _).trans (h t).symm
    map_one_left := fun t => interpolate_one _
    prop' := ?_ }⟩
  · have hc := continuous_subtype_val.comp (γ.continuous.comp (continuous_snd (X := I)))
    have hs := (continuous_subtype_val (p := fun x => x ∈ Set.Icc (0 : ℝ) 1)).comp
      (continuous_fst (Y := I))
    exact ((hs.add ((continuous_const.sub hs).mul (continuous_shrink.comp hc))).smul hc).subtype_mk _
  · rintro s t (rfl|rfl) <;> simp

end
end CatLib.DiscBraid
