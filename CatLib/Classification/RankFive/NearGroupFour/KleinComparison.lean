/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:50:59 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.KleinCore

/-! # A single Klein scalar orbit for each vacuum coefficient -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Klein
open FusionMultiplicity.NearGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {p q : Scalars Plane} (h : p.Equations)
include h

theorem orient : ∃ f : Plane ≃+ Plane, p.pair (f diag) (f diag) = 1 ∧
    p.phase (f first) = Complex.I := by
  obtain ⟨x,nx,t⟩ := exists_axis h
  let f := swap diag x (by decide) nx
  have a : (p.comap f).pair diag diag = 1 := by
    change p.pair (f diag) (f diag) = _
    rw [show f diag = x from Equiv.swap_apply_left _ _,t]
  have sq := first_square (h.comap f) a
  rw [← Complex.I_sq] at sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos|neg
  · exact ⟨f,a,pos⟩
  let s := swap first second (by decide) (by decide)
  refine ⟨s.trans f,?_,?_⟩
  · change p.pair (f (s diag)) (f (s diag)) = _
    rw [show s diag = diag from Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    exact a
  · change (p.comap f).phase (s first) = _
    rw [show s first = second from Equiv.swap_apply_left _ _,
      second_phase (h.comap f) a,neg,neg_neg]

theorem phase_ne (i : Plane) : p.phase i ≠ 0 := by
  intro z
  have eq := h.phase_add i i
  simp [double,h.phase_zero,z] at eq

variable (g : q.Equations) (v : p.vacuum = q.vacuum)
include g v

private theorem fixed_axis (a : p.pair diag diag = 1) (b : q.pair diag diag = 1)
    (m : p.phase first = q.phase first) : p = q := by
  have phase (i : Plane) : p.phase i = q.phase i := by
    rcases frame.cover i with rfl|rfl|rfl|rfl
    · exact h.phase_zero.trans g.phase_zero.symm
    · exact (diag_phase h a).trans (diag_phase g b).symm
    · exact m
    · exact (second_phase h a).trans ((congrArg Neg.neg m).trans (second_phase g b).symm)
  refine Scalars.ext ?_ phase ?_ v ?_
  · intro i j
    apply mul_right_cancel₀ (mul_ne_zero (phase_ne h i) (phase_ne h j))
    rw [← h.phase_add,phase,phase i,phase j,g.phase_add]
  · apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [turn h a,turn g b]
  have e : p.core diag = q.core diag := by
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [diag_core h a,diag_core g b]
  have s : p.core first + p.core second = q.core first + q.core second := by
    have r := core_sum h a
    rw [e,v] at r
    linear_combination (r - core_sum g b) / 2
  have sq (i : Plane) (ne : i ≠ 0) : p.core i ^ 2 = q.core i ^ 2 := by
    have r := core_relation h i ne
    rw [phase] at r
    have t := mul_left_cancel₀ (phase_ne g i) (r.trans (core_relation g i ne).symm)
    linear_combination t / 4
  have d : p.core first - p.core second = q.core first - q.core second := by
    apply mul_right_cancel₀ (off_axis_ne h a)
    conv_rhs => rw [s]
    linear_combination sq first (by decide) - sq second (by decide)
  intro i
  rcases frame.cover i with rfl|rfl|rfl|rfl
  · rw [h.origin,g.origin,v]
  · exact e
  · change p.core first = q.core first
    linear_combination (s+d)/2
  · change p.core second = q.core second
    linear_combination (s-d)/2

theorem equivalent : ∃ f : Plane ≃+ Plane, p = q.comap f := by
  obtain ⟨u,au,mu⟩ := orient h
  obtain ⟨w,aw,mw⟩ := orient g
  have eq := fixed_axis (h.comap u) (g.comap w) v au aw (mu.trans mw.symm)
  refine ⟨u.symm.trans w,?_⟩
  have r := congrArg (fun x => x.comap u.symm) eq
  simpa only [Scalars.comap,AddEquiv.apply_symm_apply,AddEquiv.trans_apply] using r

end CatLib.NearGroupFour.Klein
