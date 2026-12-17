/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:54:11 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Steps

/-! # A canonical predecessor for each nonzero E₈ label

Subtracting a suitable positive root lowers the level
except on multiples of the node-zero fundamental weight. There the
horizontal step from node seven still strictly increases the secondary
grading. This gives induction from the vacuum at every level.
-/

@[expose] public section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k l : ℕ}

theorem eps_0 : eps 0 = ![0,0,0,0,0,0,0,1] := by decide +kernel
theorem eps_1 : eps 1 = ![0,0,0,0,0,0,1,-1] := by decide +kernel
theorem eps_2 : eps 2 = ![0,0,0,0,0,1,-1,0] := by decide +kernel
theorem eps_3 : eps 3 = ![0,0,0,0,1,-1,0,0] := by decide +kernel
theorem eps_4 : eps 4 = ![0,0,0,1,-1,0,0,0] := by decide +kernel
theorem eps_5 : eps 5 = ![0,1,1,-1,0,0,0,0] := by decide +kernel
theorem eps_6 : eps 6 = ![0,-1,1,0,0,0,0,0] := by decide +kernel
theorem eps_7 : eps 7 = ![1,1,-1,0,0,0,0,0] := by decide +kernel
theorem eps_9 : eps 9 = ![-1,1,0,0,0,0,0,0] := by decide +kernel
theorem eps_23 : eps 23 = ![1,0,0,0,0,0,0,-1] := by decide +kernel

/-- Prefer the highest available level-raising step. -/
def preferred (x : Weight .E₈ l) : Fin 120 :=
  if 0 < x.val 7 then 0
  else if 0 < x.val 6 then 1
  else if 0 < x.val 5 then 2
  else if 0 < x.val 4 then 3
  else if 0 < x.val 3 then 4
  else if 0 < x.val 1 ∧ 0 < x.val 2 then 5
  else if 0 < x.val 2 then 6
  else if 0 < x.val 0 ∧ 0 < x.val 1 then 7
  else if 0 < x.val 1 then 9
  else 23

/-- A label at which one may subtract the chosen step. -/
def predecessor (x : Weight .E₈ l) (i : Fin 120) : Fin 8 → ℕ :=
  fun j => (x.degree j - eps i j).toNat

theorem preferred_le (x : Weight .E₈ l) (h : 0 < E₈.level x.val) (j : Fin 8) :
    eps (preferred x) j ≤ x.degree j := by
  rw [level_eq] at h
  unfold preferred
  split_ifs <;> fin_cases j <;> simp [eps_0,eps_1,eps_2,eps_3,eps_4,eps_5,eps_6,eps_7,eps_9,eps_23,Weight.degree] <;> omega

theorem preferred_degree (x : Weight .E₈ l) (h : 0 < E₈.level x.val) :
    x.degree = (fun j => (predecessor x (preferred x) j : ℤ)) + eps (preferred x) := by
  ext j
  have he := preferred_le x h j
  rw [Pi.add_apply,predecessor,Int.toNat_of_nonneg (by omega),sub_add_cancel]

theorem preferred_level (x : Weight .E₈ l) (h : 0 < E₈.level x.val) :
    E₈.level x.val = E₈.level (predecessor x (preferred x)) +
      stepLevel (preferred x) := by
  have e : (E₈.level x.val : ℤ) = E₈.level (predecessor x (preferred x)) +
      E₈.signedLevel (eps (preferred x)) := by
    rw [← signedLevel_cast, ← signedLevel_cast, ← map_add]
    exact congrArg E₈.signedLevel (preferred_degree x h)
  rw [eps_level] at e
  omega

theorem label_step (x : Weight .E₈ k) (h : 0 < E₈.level x.val) :
    ∃ b : Weight .E₈ k, x.degree = b.degree + eps (preferred x) ∧ size b < size x := by
  have he := preferred_level x h
  let b : Weight .E₈ k := ⟨predecessor x (preferred x),by have := x.property; omega⟩
  have hb : x.degree = b.degree + eps (preferred x) := preferred_degree x h
  exact ⟨b,hb,size_step b x _ hb⟩

theorem adjoint_induction {P : Weight .E₈ k → Prop}
    (add : ∀ (a b : Weight .E₈ k) (j : Bool × Fin 120), b.degree = a.degree + step j → P a → P b)
    (unit : P (Weight.vacuum .E₈ k)) (a : Weight .E₈ k) : P a := by
  induction a using WellFounded.induction (measure size).wf with
  | h x ih =>
    by_cases h : 0 < E₈.level x.val
    · obtain ⟨b,e,s⟩ := label_step x h
      exact add b x (true,preferred x) e (ih b s)
    have he : x = Weight.vacuum .E₈ k := by
      apply Subtype.ext
      ext i
      change x.val i = 0
      exact Nat.eq_zero_of_le_zero ((E₈.coord_le_level x.val i).trans (by omega))
    exact he.symm ▸ unit

end CatLib.WZW.TypeE8
