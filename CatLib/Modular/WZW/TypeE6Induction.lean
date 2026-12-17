/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:36:04 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Letter
public import CatLib.Modular.WZW.CharacterOrbit

/-! # Generating the E₆ alcove by its two minuscule modules

The two orbits together provide steps of level one towards each
fundamental node. A label of level r therefore has a path of r
steps from the vacuum that stays within the alcove.
-/

@[expose] public section
namespace CatLib.WZW.TypeE6
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k l : ℕ}

theorem level_eq (a : Fin 6 → ℕ) :
    E₆.level a = a 0 + 2*a 1 + 2*a 2 + 3*a 3 + 2*a 4 + a 5 := by
  simp [level,comark,rank,Fin.sum_univ_succ,add_assoc]

theorem eps_level (i : Fin 27) : E₆.signedLevel (eps i) =
    if i.val < 6 then 1 else if i.val < 21 then 0 else -1 := by
  simp only [signedLevel,rank,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  revert i
  decide +kernel

theorem step_level_le (j : Bool × Fin 27) : E₆.signedLevel (step j) ≤ 1 := by
  rcases j with ⟨_ | _,j⟩ <;> simp only [step,Bool.false_eq_true,ite_false,ite_true,map_neg] <;>
    rw [eps_level] <;> split_ifs <;> decide

theorem level_eq_add (a : Weight .E₆ k) (x : Weight .E₆ l) (j : Bool × Fin 27)
    (h : x.degree = a.degree + step j) :
    (E₆.level x.val : ℤ) = E₆.level a.val + E₆.signedLevel (step j) := by
  rw [← signedLevel_cast,← signedLevel_cast,← map_add]
  exact congrArg E₆.signedLevel h

/-- Use the highest allowed step, breaking ties between signs by simple coordinates. -/
def preferred (x : Weight .E₆ l) : Bool × Fin 27 :=
  if 0 < x.val 0 then (true,0)
  else if 0 < x.val 5 then (false,26)
  else if 0 < x.val 2 then (true,1)
  else if 0 < x.val 4 then (false,25)
  else if 0 < x.val 3 then (false,24)
  else (true,5)

theorem preferred_level (x : Weight .E₆ l) :
    E₆.signedLevel (step (preferred x)) = 1 := by
  unfold preferred
  split_ifs <;> simp [step] <;> rw [eps_level] <;> decide

theorem preferred_le (x : Weight .E₆ l) (h : 0 < E₆.level x.val) (i : Fin 6) :
    step (preferred x) i ≤ x.degree i := by
  rw [level_eq] at h
  unfold preferred
  split_ifs <;> fin_cases i <;> simp [step,eps,Weight.degree] <;> omega

theorem label_step (x : Weight .E₆ k) (h : 0 < E₆.level x.val) :
    ∃ b : Weight .E₆ k,
      x.degree = b.degree + step (preferred x) ∧ E₆.level b.val + 1 = E₆.level x.val := by
  let d := fun i => (x.degree i - step (preferred x) i).toNat
  have hd : x.degree = (fun i => (d i : ℤ)) + step (preferred x) := by
    ext i
    rw [Pi.add_apply, Int.toNat_of_nonneg (sub_nonneg.mpr (preferred_le x h i)),
      sub_add_cancel]
  have hl := congrArg E₆.signedLevel hd
  rw [map_add,preferred_level,signedLevel_cast] at hl
  change E₆.signedLevel (fun i => (x.val i : ℤ)) = _ at hl
  rw [signedLevel_cast] at hl
  have e : E₆.level d + 1 = E₆.level x.val := by omega
  exact ⟨⟨d,by have := x.property; omega⟩,hd,e⟩

theorem vector_induction {P : Weight .E₆ k → Prop}
    (add : ∀ (a b : Weight .E₆ k) (j : Bool × Fin 27), b.degree = a.degree + step j → P a → P b)
    (unit : P (Weight.vacuum .E₆ k)) (a : Weight .E₆ k) : P a := by
  induction a using WellFounded.induction (measure fun b : Weight .E₆ k => E₆.level b.val).wf with
  | h x ih =>
    by_cases h : 0 < E₆.level x.val
    · obtain ⟨b,e,l⟩ := label_step x h
      exact add b x _ e (ih b (show E₆.level b.val < E₆.level x.val by omega))
    have he : x = Weight.vacuum .E₆ k := by
      apply Subtype.ext
      ext i
      change x.val i = 0
      exact Nat.eq_zero_of_le_zero ((E₆.coord_le_level x.val i).trans (by omega))
    exact he.symm ▸ unit

end CatLib.WZW.TypeE6
