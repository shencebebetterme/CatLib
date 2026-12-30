/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:42:07 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.CubicPhase
public import CatLib.FusionCategory.NearGroup.ScalarEquations

/-! # Solving the reduced scalar system on C₃ -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

open NearGroup

/-- A repeated nonzero coefficient would violate the mass identity. -/
private theorem asymmetric {t z j x : ℂ} (c : Cubic z)
    (sum : j * (-t + x + x) = -t)
    (fourier : j * (-t - x) = z^2 * x)
    (prod : z^2 * x * x = (3 : ℂ)⁻¹)
    (mass : t^2+t=(3 : ℂ)⁻¹) : False := by
  unfold Cubic at c
  have e : z*t*x + t + 1/3 = 0 := by
    linear_combination (-t-x)*sum - (-t+2*x)*fourier + mass - 2*prod + t*x*c
  apply one_ne_zero (α := ℂ)
  linear_combination 3 * (t+1/3-z*t*x) * e - 2*mass + 3*t^2*prod

namespace Single
variable {p : Scalars Group} (h : p.Equations)
include h

theorem phase_gen : p.phase 1 = p.pair 1 1 ^ 2 := by
  calc
    p.phase 1 = p.phase (-1) := (h.phase_neg 1).symm
    _ = p.pair 1 1 * (p.phase 1 * p.phase 1) := h.phase_add 1 1
    _ = p.pair 1 1 ^ 2 := by rw [← pow_two,h.phase_square,pow_two]

theorem phase_eq (a : Group) : p.phase a = phase (p.pair 1 1) (-(a*a)) := by
  fin_cases a
  · exact h.phase_zero
  · exact phase_gen h
  · exact (h.phase_neg 1).trans (phase_gen h)

theorem data :
    Cubic (p.pair 1 1) ∧
    p.turn * (-p.vacuum + p.core 1 + p.core 2) = -p.vacuum ∧
    p.turn * (-p.vacuum + p.pair 1 1 ^ 2 * p.core 1 + p.pair 1 1 * p.core 2) =
      p.pair 1 1 ^ 2 * p.core 1 ∧
    p.turn * (-p.vacuum + p.pair 1 1 * p.core 1 + p.pair 1 1 ^ 2 * p.core 2) =
      p.pair 1 1 ^ 2 * p.core 2 ∧
    p.pair 1 1 ^ 2 * p.core 1 * p.core 2 = (3:ℂ)⁻¹ := by
  have pair := pair_eq_phase p.pair h.pair_zero h.pair_symm h.pair_add
  have e := h.fourier 1
  have f := h.fourier 2
  simp only [Fin.sum_univ_three,h.origin,neg_zero,h.pair_zero,one_mul,phase_eq h] at e f
  rw [pair (-1) 1,pair (-2) 1] at e
  rw [pair (-1) 2,pair (-2) 2] at f
  refine ⟨pair_cubic _ h.pair_zero h.pair_symm h.pair_add h.separates,?_,?_,?_,?_⟩
  · simpa only [Fin.sum_univ_three,h.origin] using h.core_sum
  · exact e
  · exact f
  · have q := h.opposite 1 (by decide)
    rw [phase_gen h,show (-1 : Group) = 2 by decide] at q
    simpa only [Group,Fintype.card_fin,Nat.cast_ofNat] using q

theorem different : p.core 1 ≠ p.core 2 := by
  intro eq
  obtain ⟨c,s,f,_,prod⟩ := data h
  rw [← eq] at s f prod
  refine asymmetric c s ?_ prod (by simpa only [Group,Fintype.card_fin,Nat.cast_ofNat] using h.mass)
  unfold Cubic at c
  linear_combination f - p.turn * p.core 1 * c

theorem turn_identity : p.turn * (p.pair 1 1 ^ 2 - p.pair 1 1) = p.pair 1 1 ^ 2 := by
  obtain ⟨_,_,e,f,_⟩ := data h
  apply mul_right_cancel₀ (sub_ne_zero.mpr (different h))
  linear_combination e - f

theorem turn_ne : p.turn ≠ 0 := by
  have e := turn_identity h
  intro z
  rw [z,zero_mul] at e
  exact pow_ne_zero _ (data h).1.ne_zero e.symm

variable {q : Scalars Group} (g : q.Equations)
  (vac : p.vacuum = q.vacuum) (pair : p.pair 1 1 = q.pair 1 1)
include g vac pair

theorem unordered :
    p.turn = q.turn ∧ ((p.core 1 = q.core 1 ∧ p.core 2 = q.core 2) ∨
      (p.core 1 = q.core 2 ∧ p.core 2 = q.core 1)) := by
  obtain ⟨c,s,_,_,r⟩ := data h
  obtain ⟨_,t,_,_,w⟩ := data g
  have e : p.turn = q.turn := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr c.sq_ne)
    rw [turn_identity h,pair,turn_identity g]
  have d : p.core 1 + p.core 2 = q.core 1 + q.core 2 := by
    rw [vac,e,add_assoc] at s
    rw [add_assoc] at t
    exact add_left_cancel (mul_left_cancel₀ (turn_ne g) (s.trans t.symm))
  rw [mul_assoc] at r
  rw [← pair,mul_assoc] at w
  have u := mul_left_cancel₀ (pow_ne_zero _ c.ne_zero) (r.trans w.symm)
  refine ⟨e,?_⟩
  have f : (p.core 1 - q.core 1) * (p.core 1 - q.core 2) = 0 := by
    linear_combination p.core 1 * d - u
  rcases mul_eq_zero.mp f with v|v
  · left
    exact ⟨sub_eq_zero.mp v,by linear_combination d - v⟩
  · right
    exact ⟨sub_eq_zero.mp v,by linear_combination d - v⟩

theorem orbit_eq :
    ∃ f : Group ≃+ Group, p = q.comap f := by
  obtain ⟨r,e⟩ := unordered h g vac pair
  obtain ⟨f,u,v,z⟩ : ∃ f : Group ≃+ Group,
      p.core 1 = q.core (f 1) ∧ p.core 2 = q.core (f 2) ∧ p.pair 1 1 = q.pair (f 1) (f 1) := by
    rcases e with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨AddEquiv.refl _,u,v,pair⟩
    · refine ⟨AddEquiv.neg _,u,v,?_⟩
      rw [AddEquiv.neg_apply,pair_eq_phase q.pair g.pair_zero g.pair_symm g.pair_add (-1),
        neg_mul_neg,one_mul]
      exact pair
  have z' : p.pair 1 1 = (q.comap f).pair 1 1 := z
  have c := g.comap f
  refine ⟨f,Scalars.ext ?_ ?_ r vac ?_⟩
  · intro i j
    rw [pair_eq_phase p.pair h.pair_zero h.pair_symm h.pair_add,
      pair_eq_phase (q.comap f).pair c.pair_zero c.pair_symm c.pair_add,z']
  · intro i
    rw [phase_eq h,phase_eq c,z']
  · intro i
    fin_cases i
    · exact h.origin.trans ((congrArg Neg.neg vac).trans c.origin.symm)
    · exact u
    · exact v

end Single

end CatLib.IzumiXu.Classification
