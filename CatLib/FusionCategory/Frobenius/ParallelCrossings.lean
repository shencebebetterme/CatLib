/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:03:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalExchange

/-! # Artin relations with one moving pair of parallel strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Double
open Disk.Intervals Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {G : Type} [Group G] {s : ℕ → G} {N i j k l : ℕ}

/-- Keep track of which strand was doubled and of the braid in the
larger group. In the two incident crossings the two copies cross the
other strand in succession. -/
def move (s : ℕ → G) (i j : ℕ) : G :=
  if j < i then s (i+1) else
    if j = i then s i * s (i+1) else
      if j = i+1 then s (i+1) * s i else s i

def pos (i j : ℕ) := if j = i then i+1 else if j = i+1 then i else j

theorem pos_pos (i j : ℕ) : pos i (pos i j) = j := by
  unfold pos
  split_ifs <;> omega

theorem pos_lt (h : i+1 < N) (q : j < N) : pos i j < N := by
  unfold pos
  split_ifs <;> omega

def step (s : ℕ → G) (N i : ℕ) : Equiv.Perm (Fin N × G) :=
  if h : i+1 < N then
    { toFun := fun z => (⟨pos i z.1, pos_lt h z.1.isLt⟩, move s i z.1 * z.2)
      invFun := fun z => (⟨pos i z.1, pos_lt h z.1.isLt⟩,(move s i (pos i z.1))⁻¹ * z.2)
      left_inv := by rintro ⟨j,g⟩; simp [pos_pos]
      right_inv := by rintro ⟨j,g⟩; simp [pos_pos] }
  else 1

theorem apply (h : i+1 < N) (z : Fin N) (g : G) :
    step s N i (z,g) = (⟨pos i z, pos_lt h z.isLt⟩, move s i z * g) := by
  rw [step,dite_eq_left h]
  rfl

theorem step_left (h : i+1 < N) (z : Fin N) (g : G) (q : z.val < i) :
    step s N i (z,g) = (z,s (i+1) * g) := by
  rw [apply h,move,ite_eq_left q]
  exact Prod.ext (Fin.ext (by simp [pos,show z.val ≠ i by omega,show z.val ≠ i+1 by omega])) rfl

theorem step_right (h : i+1 < N) (z : Fin N) (g : G) (q : i+1 < z.val) :
    step s N i (z,g) = (z,s i * g) := by
  rw [apply h]
  simp [pos,move,show ¬z.val < i by omega,show z.val ≠ i by omega,show z.val ≠ i+1 by omega]

variable (h : Artin s (N+1))
include h

theorem far (e : i+1 < j) (f : j+1 < N) : Commute (step s N i) (step s N j) := by
  apply Equiv.ext
  rintro ⟨z,g⟩
  have a : i+1 < N := by omega
  simp only [Equiv.Perm.mul_apply,apply a,apply f]
  refine Prod.ext (Fin.ext ?_) ?_
  · simp only
    unfold pos
    split_ifs <;> omega
  simp only [← mul_assoc]
  apply congrArg (· * g)
  rcases lt_or_ge z.val j with q|q
  · have k : pos j z = z.val := by unfold pos; split_ifs <;> omega
    have l : pos i z < j := by unfold pos; split_ifs <;> omega
    have r (p : ℕ) (w : p < j) : move s j p = s (j+1) := by rw [move,ite_eq_left w]
    rw [k,r _ q,r _ l]
    have v := h.far i (j+1) (by omega) (by omega)
    have t := h.far (i+1) (j+1) (by omega) (by omega)
    unfold move
    split_ifs
    exacts [t.eq,(v.mul_left t).eq,(t.mul_left v).eq,v.eq]
  have k : pos i z = z.val := by unfold pos; split_ifs <;> omega
  have l : i+1 < pos j z := by unfold pos; split_ifs <;> omega
  have r (p : ℕ) (w : i+1 < p) : move s i p = s i := by unfold move; split_ifs <;> first | rfl | omega
  rw [k,r _ l,r _ (by omega)]
  have v := h.far i j e (by omega)
  have t := h.far i (j+1) (by omega) (by omega)
  unfold move
  split_ifs
  exacts [t.eq,(v.mul_right t).eq,(t.mul_right v).eq,v.eq]

omit h in
private theorem left {a b c : G} (u : a*b*a = b*a*b) (v : b*c*b = c*b*c)
    (d : Commute a c) : a*(b*c)*(a*b) = (b*c)*(a*b)*c := by
  calc
    _ = (a*b*a)*c*b := by rw [mul_assoc (a*b) a,d.eq]; simp only [mul_assoc]
    _ = b*a*(b*c*b) := by rw [u]; simp only [mul_assoc]
    _ = (b*c)*(a*b)*c := by rw [v,← mul_assoc, ← mul_assoc, mul_assoc b a c,d.eq]; simp only [mul_assoc]

omit h in
private theorem middle {a b c : G} (u : a*b*a = b*a*b) (v : b*c*b = c*b*c)
    (d : Commute a c) : (a*b)*c*(b*a) = (c*b)*a*(b*c) := by
  calc
    _ = a*(b*c*b)*a := by simp only [mul_assoc]
    _ = c*(a*b*a)*c := by
      rw [v]
      simp only [mul_assoc]
      rw [← mul_assoc a c, d.eq, mul_assoc c a, d.symm.eq]
    _ = _ := by rw [u]; simp only [mul_assoc]

theorem near (e : i+2 < N) :
    step s N i * step s N (i+1) * step s N i = step s N (i+1) * step s N i * step s N (i+1) := by
  have u := h.near i (by omega)
  have v := h.near (i+1) (by omega)
  have d := h.far i (i+2) (by omega) (by omega)
  apply Equiv.ext
  rintro ⟨z,g⟩
  have a : i+1 < N := by omega
  simp only [Equiv.Perm.mul_apply,apply a,apply e]
  refine Prod.ext (Fin.ext ?_) ?_
  · simp only
    rcases show z.val < i ∨ z.val = i ∨ z.val = i+1 ∨ z.val = i+2 ∨ i+2 < z.val by omega with
      q|q|q|q|q <;> simp (disch := omega) only [pos,ite_eq_left,ite_eq_right,ite_true]
  simp only [← mul_assoc]
  apply congrArg (· * g)
  rcases show z.val < i ∨ z.val = i ∨ z.val = i+1 ∨ z.val = i+2 ∨ i+2 < z.val by omega with
    q|q|q|q|q
  · simpa [pos,move,q,show z.val < i+1 by omega,show z.val ≠ i by omega,
      show z.val ≠ i+1 by omega,show z.val ≠ i+2 by omega] using v
  · simpa (disch := omega) only [pos,move,ite_eq_left,ite_eq_right,ite_true] using left u v d
  · simpa (disch := omega) only [pos,move,ite_eq_left,ite_eq_right,ite_true] using middle u v d
  · simpa (disch := omega) only [pos,move,ite_eq_left,ite_eq_right,ite_true] using left v.symm u.symm d.symm |>.symm
  simpa [pos,move,show ¬ z.val < i by omega,show ¬ z.val < i+1 by omega,
      show z.val ≠ i by omega,show z.val ≠ i+1 by omega,show z.val ≠ i+2 by omega] using u

theorem artin : Artin (step s N) N := ⟨fun _ _ => far h,fun _ => near h⟩

end CatLib.Frobenius.Growth.Double
