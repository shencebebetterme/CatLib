/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:23:20 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Steps

/-! # A canonical predecessor for each nonzero E₇ label

Subtracting a suitable positive minuscule weight lowers the level
except on multiples of the node-one fundamental weight. There the
horizontal step from node zero still strictly increases the secondary
grading. This gives induction from the vacuum at every level.
-/

@[expose] public section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k l : ℕ}

/-- Prefer the highest available level-raising step. -/
def preferred (x : Weight .E₇ l) : Fin 28 :=
  if 0 < x.val 6 then 0
  else if 0 < x.val 5 then 1
  else if 0 < x.val 4 then 2
  else if 0 < x.val 3 then 3
  else if 0 < x.val 1 ∧ 0 < x.val 2 then 4
  else if 0 < x.val 0 ∧ 0 < x.val 1 then 5
  else if 0 < x.val 2 then 6
  else if 0 < x.val 0 then 11
  else 12

/-- A label at which one may subtract the chosen step. -/
def predecessor (x : Weight .E₇ l) (i : Fin 28) : Fin 7 → ℕ :=
  fun j => (x.degree j - eps i j).toNat

theorem preferred_le (x : Weight .E₇ l) (h : 0 < E₇.level x.val) (j : Fin 7) :
    eps (preferred x) j ≤ x.degree j := by
  rw [level_eq] at h
  unfold preferred
  split_ifs <;> fin_cases j <;> simp [eps, Weight.degree] <;> omega

theorem preferred_degree (x : Weight .E₇ l) (h : 0 < E₇.level x.val) :
    x.degree = (fun j => (predecessor x (preferred x) j : ℤ)) + eps (preferred x) := by
  ext j
  have he := preferred_le x h j
  rw [Pi.add_apply,predecessor,Int.toNat_of_nonneg (by omega),sub_add_cancel]

theorem preferred_level (x : Weight .E₇ l) (h : 0 < E₇.level x.val) :
    E₇.level x.val = E₇.level (predecessor x (preferred x)) +
      if (preferred x).val < 12 then 1 else 0 := by
  have e : (E₇.level x.val : ℤ) = E₇.level (predecessor x (preferred x)) +
      E₇.signedLevel (eps (preferred x)) := by
    rw [← signedLevel_cast, ← signedLevel_cast, ← map_add]
    exact congrArg E₇.signedLevel (preferred_degree x h)
  rw [eps_level] at e
  split_ifs at * <;> omega

theorem label_step (x : Weight .E₇ k) (h : 0 < E₇.level x.val) :
    ∃ b : Weight .E₇ k, x.degree = b.degree + eps (preferred x) ∧ size b < size x := by
  have he := preferred_level x h
  let b : Weight .E₇ k := ⟨predecessor x (preferred x),by have := x.property; omega⟩
  have hb : x.degree = b.degree + eps (preferred x) := preferred_degree x h
  exact ⟨b,hb,size_step b x _ hb⟩

theorem vector_induction {P : Weight .E₇ k → Prop}
    (add : ∀ (a b : Weight .E₇ k) (j : Bool × Fin 28), b.degree = a.degree + step j → P a → P b)
    (unit : P (Weight.vacuum .E₇ k)) (a : Weight .E₇ k) : P a := by
  induction a using WellFounded.induction (measure size).wf with
  | h x ih =>
    by_cases h : 0 < E₇.level x.val
    · obtain ⟨b,e,s⟩ := label_step x h
      exact add b x (true,preferred x) e (ih b s)
    have he : x = Weight.vacuum .E₇ k := by
      apply Subtype.ext
      ext i
      change x.val i = 0
      exact Nat.eq_zero_of_le_zero ((E₇.coord_le_level x.val i).trans (by omega))
    exact he.symm ▸ unit

end CatLib.WZW.TypeE7
