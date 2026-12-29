/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:54:53 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Indicator
public import CatLib.Classification.RankFive.Indicators

/-!
# Simultaneous inequalities for the two rotation traces

The conductor constraints are weakened to rational inequalities, keeping
the boundary case of conductor eight separate. This permits a calculation
with no choice of discriminant or conductor for the final small rows.
Compare S. Palcoux, *Grothendieck rings of complex fusion categories:
rank 5*, hexagon:2611.00986v3, §10, (10.2), pp. 19–20.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Consequences of the two joint estimates and the reciprocal trace
estimate, with explicit rational upper bounds. -/
structure RotationBounds (δ γ : ℝ) : Prop where
  first : γ ≤ 9/20 ∨ 2*δ + γ ≤ 71/100
  second : 8*δ^2 ≤ 1 ∨ 4*δ + γ ≤ 27/20
  boundary : 8*δ^2 < 1 ∨ 2*δ + γ ≤ 71/100 ∨ 4*δ + γ ≤ 27/20

theorem RotationBounds.of_conductor {δ γ : ℝ} (c : ℕ)
    (low : c = 5 ∨ 8 ≤ c) (square : δ^2 ≤ 1/(c : ℝ))
    (odd : Odd c → |γ| ≤ 1/Real.sqrt c)
    (even : Even c → 2*|δ| + |γ| ≤ 2/Real.sqrt c)
    (five : c = 5 → |4*δ + γ| ≤ 3/Real.sqrt 5) :
    RotationBounds δ γ := by
  have lo : (5 : ℝ) ≤ c := by exact_mod_cast (show 5 ≤ c by omega)
  have s : 20 / 9 ≤ Real.sqrt c := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by linarith)
  have odd_le (h : Odd c) : γ ≤ 9/20 :=
    (le_abs_self _).trans ((odd h).trans <|
      (div_le_iff₀ (by linarith : 0 < Real.sqrt c)).mpr (by linarith))
  rcases low with rfl|hi
  · have hc : Odd 5 := by decide
    have r : 4 * δ + γ ≤ 27/20 := by
      norm_num at s
      exact ((le_abs_self _).trans (five rfl)).trans <| (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨.inl (odd_le hc),.inr r,.inr (.inr r)⟩
  have e : (8 : ℝ) ≤ c := by exact_mod_cast hi
  have pos : (0 : ℝ) < c := by linarith
  have v := (le_div_iff₀ pos).mp square
  rcases Nat.even_or_odd c with h|h
  · have lower : 200/71 ≤ Real.sqrt c := (Real.le_sqrt (by norm_num) pos.le).mpr (by linarith)
    have r : 2*δ + γ ≤ 71/100 := by
      calc
        _ ≤ 2*|δ| + |γ| := by gcongr <;> exact le_abs_self _
        _ ≤ 2 / Real.sqrt c := even h
        _ ≤ _ := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have b : 8*δ^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr e) (sq_nonneg δ)]
    exact ⟨.inr r,.inl b,.inr (.inl r)⟩
  · have hi' : (8 : ℝ) < c := by
      have n : c ≠ 8 := fun eq => (by decide : ¬ Odd 8) (eq ▸ h)
      exact_mod_cast (show 8 < c by omega)
    have b : 8*δ^2 < 1 := by
      by_cases z : δ = 0
      · norm_num [z]
      nlinarith [mul_pos (sub_pos.mpr hi') (sq_pos_of_ne_zero z)]
    exact ⟨.inl (odd_le h),.inl b.le,.inl b⟩

namespace Orbit
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {o : InvolutionOrbit C} (q : Orbit o)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

/-- Difference of the conjugates of the reciprocal global dimension. -/
def delta : ℝ := 1 / q.otherD - 1 / D

/-- Difference of the conjugates of the normalized rotation trace. -/
def gamma (a b : ℝ) : ℝ :=
  weight a b q.otherW q.otherZ q.otherD - weight a b o.w o.z D

/-- The constraints on the sum of the paired indicators and the
indicator of the fixed noninvertible. -/
structure TraceBounds (a b : ℝ) : Prop where
  moving : -2 ≤ a ∧ a ≤ 2
  fixed : -1 ≤ b ∧ b ≤ 1
  swap : o.parameters.dualSwap = true → a = 0
  odd : Odd q.f → 2 + a*q.u + b*q.v = 1
  norm : weight a b o.w o.z D ^ 2 ≤ 5 * (1 / D)
  joint : RotationBounds q.delta (q.gamma a b)

theorem trace_bounds (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
    (joint : RotationBounds q.delta (q.gamma (o.movingSign p) (o.fixedSign p))) :
    q.TraceBounds (o.movingSign p) (o.fixedSign p) := by
  refine ⟨(o.sign_bounds p).1,(o.sign_bounds p).2,o.moving_zero p,?_,?_,joint⟩
  · intro h
    have eq := odd_codegree_indicator o.rank p hs q.χ q.codegree h
    rw [o.indicator_row p q.pos,q.entry_u,q.entry_v] at eq
    exact_mod_cast eq
  · have v := indicatorPerron_norm_le p hs hp
    rw [o.indicator_weight,o.rank,perronReciprocal_re,Complex.norm_real,Real.norm_eq_abs] at v
    rw [Nat.cast_ofNat] at v
    rw [one_div]
    simpa only [sq_abs,Real.sq_sqrt (show 0 ≤ 5 * D⁻¹ by
      have h := fusionGlobalFPDim_pos (C := C)
      positivity)] using pow_le_pow_left₀ (abs_nonneg _) v 2

/-- The trace and gap identities in (10.2), in real coordinates. -/
theorem delta_eq : q.delta = 1/2 - 1/(q.f : ℝ) - 2 * (1/D) := by
  unfold delta
  linarith [q.column_moments.1]

theorem gamma_eq (a b : ℝ) : q.gamma a b =
    1 - (2 + a*q.u + b*q.v) / q.f - 2 * weight a b o.w o.z D := by
  obtain ⟨c,x,z⟩ := q.column_moments
  unfold gamma weight
  simp only [div_eq_mul_inv] at c x z ⊢
  linear_combination 2*c + a*x + b*z

theorem delta_sq : q.delta^2 = (1/2 - 1/(q.f : ℝ))^2 - 4*(1/(D*q.otherD)) := by
  have h : 1/2 - 1/(q.f : ℝ) = 1/D + 1/q.otherD := by linarith [q.column_moments.1]
  rw [h,delta]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

namespace TraceBounds
variable {q} {a b : ℝ} (h : q.TraceBounds a b)
include h

theorem gamma_odd (odd : Odd q.f) :
    q.gamma a b = 1 - 1/(q.f : ℝ) - 2 * weight a b o.w o.z D := by
  rw [q.gamma_eq,h.odd odd]

theorem rational_bound : ((2 + a*q.u + b*q.v)/(q.f : ℝ))^2 ≤ 5/(q.f : ℝ) := by
  have pos : 0 < (q.f : ℝ) := by exact_mod_cast q.f_pos
  rw [div_pow,div_le_div_iff₀ (by positivity) pos,sq (q.f : ℝ),← mul_assoc,
    mul_le_mul_iff_left₀ pos,q.f_cast]
  have t : a^2 ≤ 2^2 := sq_le_sq' h.moving.1 h.moving.2
  have s : b^2 ≤ 1^2 := sq_le_sq' h.fixed.1 h.fixed.2
  have p := mul_le_mul_of_nonneg_right t (sq_nonneg (q.u : ℝ))
  have r := mul_le_mul_of_nonneg_right s (sq_nonneg (q.v : ℝ))
  nlinarith [sq_nonneg (2 - a*q.u),sq_nonneg (1 - b*q.v),sq_nonneg (a*q.u - 2*b*q.v)]

end TraceBounds
end Orbit
end CatLib.RankFive.InvolutionOrbit
