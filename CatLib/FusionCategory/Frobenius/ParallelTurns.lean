/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:04:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParallelCrossings

/-! # The internal correction to an interval twist after doubling a strand -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Double
open Disk.Intervals Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {G : Type} [Group G] {s : ℕ → G} {N i j k l : ℕ}

theorem wind_left (e : i+l < N) (z : Fin N) (g : G) (q : z.val < i) :
    wind (step s N) i l (z,g) = (z,wind s (i+1) l * g) := by
  induction l generalizing i g with
  | zero => simp [wind]
  | succ l ih =>
    rw [wind,wind,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,step_left (by omega) z g q,
      ih (by omega) _ (by omega),step_left (by omega) z _ q]
    simp only [mul_assoc]

theorem twist_left (e : i+l ≤ N) (z : Fin N) (g : G) (q : z.val < i) :
    twist (step s N) i l (z,g) = (z,twist s (i+1) l * g) := by
  induction l generalizing i g with
  | zero => simp [twist]
  | succ l ih =>
    rw [twist,twist,Equiv.Perm.mul_apply,wind_left (by omega) z g q,ih (by omega) _ (by omega)]
    simp only [mul_assoc]

theorem wind_right (e : i+l < N) (z : Fin N) (g : G) (q : i+l < z.val) :
    wind (step s N) i l (z,g) = (z,wind s i l * g) := by
  induction l generalizing i g with
  | zero => simp [wind]
  | succ l ih =>
    rw [wind,wind,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,step_right (by omega) z g (by omega),
      ih (by omega) _ (by omega),step_right (by omega) z _ (by omega)]
    simp only [mul_assoc]

theorem twist_right (e : i+l ≤ N) (z : Fin N) (g : G) (q : i+l ≤ z.val) :
    twist (step s N) i l (z,g) = (z,twist s i l * g) := by
  induction l generalizing i g with
  | zero => simp [twist]
  | succ l ih =>
    rw [twist,twist,Equiv.Perm.mul_apply,wind_right (by omega) z g (by omega),
      ih (by omega) _ (by omega)]
    simp only [mul_assoc]

theorem at_first (e : i+1 < N) (g : G) :
    step s N i (⟨i, by omega⟩,g) = (⟨i+1,e⟩,s i * s (i+1) * g) := by
  rw [apply e]; simp [pos,move]

theorem at_second (e : i+1 < N) (g : G) :
    step s N i (⟨i+1,e⟩,g) = (⟨i, by omega⟩,s (i+1) * s i * g) := by
  rw [apply e]; simp [pos,move]

theorem wind_more (e : i+l < N) (z : Fin N) (g : G) (a : i < z.val) (b : z.val ≤ i+l) :
    wind (step s N) i l (z,g) = (z,wind s i (l+1) * g) := by
  induction l generalizing i g with
  | zero => omega
  | succ l ih =>
    rw [wind,wind,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    by_cases q : z.val = i+1
    · rw [show z = ⟨i+1,by omega⟩ from Fin.ext q,at_second (by omega),wind_left (by omega) _ _ (by simp),at_first (by omega),wind]
      simp only [mul_assoc]
    rw [step_right (by omega) z g (by omega),ih (by omega) _ (by omega) (by omega),
      step_right (by omega) z _ (by omega)]
    simp only [mul_assoc]


variable (h : Artin s (N+1))
include h

theorem twist_more (e : i+l ≤ N) (z : Fin N) (g : G) (a : i ≤ z.val) (b : z.val < i+l) :
    twist (step s N) i l (z,g) = (z,twist s i (l+1) * (s z.val ^ 2)⁻¹ * g) := by
  induction l generalizing i g z with
  | zero => omega
  | succ l ih =>
    have more (x : Fin N) (t : G) (q : i < x.val) (r : x.val < i+(l+1)) :
        twist (step s N) i (l+1) (x,t) = (x,twist s i (l+1+1) * (s x.val ^ 2)⁻¹ * t) := by
      rw [twist,twist,Equiv.Perm.mul_apply,wind_more (by omega) x t q (by omega),
        ih (by omega) _ _ q (by omega)]
      have d := (wind_local h i (l+1) x.val (by omega) q (by omega)).pow_right 2 |>.inv_right
      simp only [mul_assoc]
      rw [← mul_assoc (_ ^ 2)⁻¹,← d.eq,mul_assoc]
    by_cases w : i < z.val
    · exact more z g w b
    rw [show z = ⟨i,by omega⟩ from Fin.ext (show z.val = i by omega)]
    cases l with
    | zero => simp [twist,wind,sq]
    | succ l =>
      apply (step s N i).injective
      have commute := twist_local (artin h) i (l+1+1) i e le_rfl (by omega)
      rw [← Equiv.Perm.mul_apply,commute.symm.eq,Equiv.Perm.mul_apply,at_first (by omega),
        more _ _ (by simp) (by simp),at_first (by omega)]
      have K := (twist_local h i (l+1+1+1) i (by omega) le_rfl (by omega)).mul_right
        (twist_local h i (l+1+1+1) (i+1) (by omega) (by omega) (by omega))
      have v : SemiconjBy (s i * s (i+1)) (s i) (s (i+1)) := by
        rw [SemiconjBy,h.near i (by omega),mul_assoc]
      have d := (v.pow_right 2).inv_right
      simp only [← mul_assoc]
      rw [K.symm.eq,mul_assoc _ (s i * s (i+1)) _,d.eq]
      simp only [mul_assoc]

end CatLib.Frobenius.Growth.Double
