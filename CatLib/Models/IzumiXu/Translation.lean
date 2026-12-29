/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:54:28 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.PentagonTransport

/-! # Translation at one vertex by an invertible C₃ line

On group labels the translation is the difference of the endpoint
marks. On a triple of noninvertible labels it shifts the character
of the multiplicity space and fixes its copy index. The trivalent
change of basis also has a power of ω, calculated in `exponent`.
-/

@[expose] public section
namespace CatLib.IzumiXu.Translation
open Coeff
abbrev Mark := Fin 3

variable (s : Branch)

theorem times_raw (x y : R) : times s x y = raw s x y := by
  unfold times
  split
  · next h => rcases h with rfl|rfl <;> simp [raw,mul,prod,Prod.ext_iff]
  · simp [withR_apply]

set_option maxHeartbeats 2000000 in
theorem phase_left (x y : R) : times s (phase x) y = phase (times s x y) := by
  rw [times_raw,times_raw]
  simp [raw,phase,mul,prod,Prod.ext_iff]
  ring_nf
  simp

set_option maxHeartbeats 2000000 in
theorem times_comm (x y : R) : times s x y = times s y x := by
  rw [times_raw,times_raw]
  simp [raw,mul,prod,Prod.ext_iff]
  ring_nf
  simp

theorem phase_right (x y : R) : times s x (phase y) = phase (times s x y) := by
  rw [times_comm,phase_left,times_comm s y]

theorem phase_cube (x : R) : phase (phase (phase x)) = x := by
  ext <;> simp [phase] <;> abel

def act (p : Mark) (x : R) : R := rot p.val x

theorem act_times (p q : Mark) (x y : R) :
    times s (act p x) (act q y) = act (p+q) (times s x y) := by
  fin_cases p <;> fin_cases q <;>
    simp [act,rot,phase_left,phase_right,phase_cube]

def move (u v : Mark) (a : Label) : Label :=
  if a.val < 3 then ⟨(a.val + u.val + 3 - v.val)%3, by omega⟩ else 3

def edge (u v : Mark) : Label ≃ Label where
  toFun := move u v
  invFun := move v u
  left_inv := (show ∀ u v a, move v u (move u v a) = a by decide +kernel) u v
  right_inv := (show ∀ u v a, move v u (move u v a) = a by decide +kernel) v u

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def shift (v w : Mark) (a b c : Label) (i : ℕ) : ℕ :=
  if a = 3 ∧ b = 3 ∧ c = 3 then translate i (w.val + 3 - v.val) else i

theorem in_range : ∀ (u v w : Mark) (a b c : Label) (i : Fin (rule s a b c)),
    shift v w a b c i < rule s (edge u v a) (edge v w b) (edge u w c) := by
  cases s <;> decide +kernel


theorem reverse_in_range : ∀ (u v w : Mark) (a b c : Label)
    (i : Fin (rule s (edge u v a) (edge v w b) (edge u w c))),
    shift w v a b c i < rule s a b c := by cases s <;> decide +kernel

theorem unshift : ∀ (v w : Mark) (a b c : Label) (i : Fin (rule s a b c)),
    shift w v a b c (shift v w a b c i) = i := by cases s <;> decide +kernel

theorem shift_back : ∀ (u v w : Mark) (a b c : Label)
    (i : Fin (rule s (edge u v a) (edge v w b) (edge u w c))),
    shift v w a b c (shift w v a b c i) = i := by cases s <;> decide +kernel

def slot (u v w : Mark) (a b c : Label) :
    Fin (rule s a b c) ≃ Fin (rule s (edge u v a) (edge v w b) (edge u w c)) where
  toFun i := ⟨_,in_range s u v w a b c i⟩
  invFun i := ⟨_,reverse_in_range s u v w a b c i⟩
  left_inv i := Fin.ext (unshift s v w a b c i)
  right_inv i := Fin.ext (shift_back s u v w a b c i)

/-- Exponent of the scalar for a triangle with at most one nonzero mark. -/
def exponent (u v w : Mark) (a b c : Label) (i : ℕ) : Mark :=
  if a.val < 3 then if b.val < 3 then 0 else -(w * (Fin.ofNat 3 a.val))
  else if b.val < 3 then -(u * (Fin.ofNat 3 b.val))
  else if c.val < 3 then v * (Fin.ofNat 3 c.val)
  else u * (Fin.ofNat 3 i) + w * (w - (Fin.ofNat 3 i))

def rotate : (symbols s).PhaseAction Mark where
  act := act
  id _ := rfl
  zero p := by fin_cases p <;> simp [act,rot,phase]
  add p x y := by fin_cases p <;> simp [act,rot,phase] <;> abel_nf <;> simp
  times := act_times s

def action : (symbols s).Relabeling Mark Mark := ⟨edge,slot s,exponent⟩

end CatLib.IzumiXu.Translation
