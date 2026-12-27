/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/PlaneConfiguration.
-/
module

public import CatLib.BraidGroup.Configuration.Reduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Counterclockwise half twists of two adjacent points -/

@[expose] public section

open Function Equiv Real CatLib.Garside.Perm
open scoped unitInterval

namespace CatLib.PlaneConfiguration

noncomputable section

variable {m : ℕ} (i : Fin m)

/-- Opposite endpoints of the rotating diameter of radius one half, all other
points remaining fixed. The angle is π times the parameter. -/
def rotate (t : ℝ) (k : Fin (m+1)) : ℂ :=
  if k = i.castSucc then ⟨i.val + 1 + (1 - cos (π * t)) / 2,-sin (π * t) / 2⟩
  else if k = i.succ then ⟨i.val + 1 + (1 + cos (π * t)) / 2,sin (π * t) / 2⟩
  else ⟨k.val + 1,0⟩

theorem rotate_continuous : Continuous (rotate i) := by
  apply continuous_pi
  intro k
  unfold rotate
  split_ifs <;> simp only [Complex.mk_eq_add_mul_I] <;> fun_prop

@[simp] theorem rotate_zero : rotate i 0 = (base (m+1)).val := by
  funext k
  unfold rotate
  split_ifs with h h' <;> try subst k
  all_goals apply Complex.ext <;> simp [base]

@[simp] theorem rotate_one : rotate i 1 = (base (m+1)).val ∘ adjSwap i := by
  funext k
  simp only [rotate,comp_apply,adjSwap_apply]
  split_ifs with h h' <;> try subst k
  all_goals apply Complex.ext <;> simp [base]

theorem rotate_lt (t : ℝ) {k l : Fin (m+1)} (h : k < l)
    (he : ¬ (k = i.castSucc ∧ l = i.succ)) : (rotate i t k).re < (rotate i t l).re := by
  have near_lt {a b : ℕ} (h : a < b) : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
  have hr := Real.cos_le_one (π * t)
  have hl := Real.neg_one_le_cos (π * t)
  have hkl := near_lt (a := k.val) (b := l.val) h
  simp only [rotate, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs <;> first | omega | linarith |
    (have := near_lt (a := i.val+1) (b := l.val) (by omega); push_cast at this; linarith) |
    (have := near_lt (a := k.val) (b := i.val) (by omega); linarith)

theorem rotate_injective (t : ℝ) : Injective (rotate i t) := by
  suffices ∀ k l, k < l → rotate i t k ≠ rotate i t l by
    intro k l h
    exact le_antisymm (le_of_not_gt fun e => this l k e h.symm)
      (le_of_not_gt fun e => this k l e h)
  intro k l h he
  by_cases hk : k = i.castSucc ∧ l = i.succ
  · obtain ⟨rfl,rfl⟩ := hk
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp [rotate,Fin.ext_iff] at hr hi
    have h₁ : cos (π * t) = 0 := by linarith
    have h₂ : sin (π * t) = 0 := by linarith
    simpa [h₁,h₂] using sin_sq_add_cos_sq (π * t)
  exact (rotate_lt i t h hk).ne (congrArg Complex.re he)

theorem rotate_admits_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    Admits (rotate i t) 1 := by
  intro k l hk
  by_cases h : k = i.castSucc ∧ l = i.succ
  · obtain ⟨rfl,rfl⟩ := h
    have h₁ := cos_nonneg_of_neg_pi_div_two_le_of_le (x := π*t)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    simp [rotate,Fin.ext_iff]
    linarith
  exact (rotate_lt i t hk h).le

theorem rotate_admits_right {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    Admits (rotate i t) (adjSwap i) := by
  intro k l hk
  rcases lt_trichotomy k l with h|h|h
  · apply (rotate_lt i t h _).le
    rintro ⟨rfl,rfl⟩
    simp [Fin.lt_def] at hk
  · exact (h ▸ le_rfl)
  · have he : l = i.castSucc ∧ k = i.succ := by
      by_contra e
      exact hk.not_ge (adjSwap_lt_adjSwap h e).le
    obtain ⟨rfl,rfl⟩ := he
    have h₁ := cos_nonpos_of_pi_div_two_le_of_le (x := π*t)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    simp [rotate,Fin.ext_iff]
    linarith

def midpoint : Unordered (m+1) where
  val := rotate i (1/2)
  property := by
    intro k l h
    apply key_lt_iff.mpr
    by_cases he : k = i.castSucc ∧ l = i.succ
    · obtain ⟨rfl,rfl⟩ := he
      right
      norm_num [rotate,Fin.ext_iff,show π * (1/2) = π/2 by ring]
    exact .inl (rotate_lt i _ h he)

def quarterLeft : Path (midpoint i) (base (m+1)) where
  toFun t := project (rotate i ((1 - (t : ℝ)) / 2))
  continuous_toFun := continuous_project ((rotate_continuous i).comp
    (show Continuous fun t : I => (1-(t : ℝ))/2 by fun_prop)) (fun _ => rotate_injective i _)
  source' := by simp only [Set.Icc.coe_zero,sub_zero];exact project_val (midpoint i)
  target' := by simp

def quarterRight : Path (midpoint i) (base (m+1)) where
  toFun t := project (rotate i ((1 + (t : ℝ)) / 2))
  continuous_toFun := continuous_project ((rotate_continuous i).comp
    (show Continuous fun t : I => (1+(t : ℝ))/2 by fun_prop)) (fun _ => rotate_injective i _)
  source' := by simp only [Set.Icc.coe_zero,add_zero];exact project_val (midpoint i)
  target' := by norm_num

def halfTwist : Path (base (m+1)) (base (m+1)) :=
  (quarterLeft i).symm.trans (quarterRight i)

theorem halfTwist_apply (t : I) : halfTwist i t = project (rotate i t) := by
  rw [halfTwist,Path.trans_apply]
  split
  · change project (rotate i ((1 - (1 - 2 * (t : ℝ))) / 2)) = _
    rw [show (1 - (1 - 2 * (t : ℝ))) / 2 = (t : ℝ) by ring]
  · change project (rotate i ((1 + (2 * (t : ℝ)-1)) / 2)) = _
    rw [show (1 + (2 * (t : ℝ)-1)) / 2 = (t : ℝ) by ring]

open Path.Homotopic.Quotient renaming mk → pathClass

private lemma quarter_eq {p : Perm (Fin (m+1))} (γ : Path (midpoint i) (base (m+1)))
    (f : I → ℝ) (hc : Continuous f) (hs : f 0 = 1/2) (he : rotate i (f 1) = (base (m+1)).val ∘ p)
    (hg : ∀ t, project (rotate i (f t)) = γ t) (ha : ∀ t, Admits (rotate i (f t)) p)
    (h : Admits (midpoint i).val p) :
    pathClass γ = pathClass (stretch (midpoint i) h) := by
  have hx : Admits (midpoint i).val (1*p) := by simpa
  have ht := admissible_triangle (p := p) γ (rotate i ∘ f) ((rotate_continuous i).comp hc)
    (fun _ => rotate_injective _ _) hg (by rw [comp_apply,hs];rfl) he
    (fun s => by simpa using ha s) hx (admits_one _)
  simpa only [stretch_base,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl,
    one_mul] using ht

theorem halfTwist_class : loop (halfTwist i) = geometric (adjSwap i) := by
  have hp : Admits (midpoint i).val (adjSwap i) :=
    rotate_admits_right _ le_rfl (by norm_num)
  have h1 := quarter_eq i (quarterLeft i) (fun t => (1 - (t : ℝ)) / 2) (by fun_prop)
    (by simp) (by simp) (fun _ => rfl) (fun t =>
      rotate_admits_left _ (by linarith [t.property.2]) (by linarith [t.property.1])) (admits_one _)
  have h2 := quarter_eq i (quarterRight i) (fun t => (1 + (t : ℝ)) / 2) (by fun_prop)
    (by simp) (by norm_num) (fun _ => rfl) (fun t =>
      rotate_admits_right _ (by linarith [t.property.1]) (by linarith [t.property.2])) hp
  rw [← adjSwap_inv i, ← arc_eq hp]
  unfold loop halfTwist
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,h1,h2]
  rfl

end
end CatLib.PlaneConfiguration
