/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:14:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairNorm

/-! # The determinant on the two remaining Fibonacci pairs

Coordinates (r,s) mean r+s t with t² = 1+t. We test divisibility
in the quadratic order before specializing to any residue ring.
-/
@[expose] public section
namespace CatLib.Frobenius.Tower.OrbitDegree.Golden
set_option maxHeartbeats 2000000

abbrev Coeff := ℤ × ℤ

def mul (a b : Coeff) : Coeff :=
  (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1 + a.2*b.2)

def minor (u v w b c : Coeff) : Coeff :=
  mul (mul u v) (c-b) + mul w (mul u u - mul v v)

def norm (a : Coeff) := a.1^2 + a.1*a.2 - a.2^2

def clears (a : Coeff) : Prop :=
  norm a ≠ 0 ∧ norm a ∣ 4*a.1 + 2*a.2 ∧ norm a ∣ 2*a.1 - 4*a.2

instance (a : Coeff) : Decidable (clears a) := by unfold clears; infer_instance

def digit (i : Fin 3) : Coeff := if i = 0 then (0,0) else if i = 1 then (1,0) else (0,1)

def Thin (a : Coeff) : Prop := ∃ i, digit i = a

theorem thin_of_sum {u v : ℕ} (le : u+v ≤ 1) : Thin (u,v) := by
  rcases show u = 0 ∧ v = 0 ∨ u = 1 ∧ v = 0 ∨ u = 0 ∧ v = 1 by omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

private theorem table : ∀ i j k r s : Fin 3,
    let m := minor (digit i) (digit j) (digit k) (digit r) (digit s)
    m = (0,0) ∨ clears m := by decide +kernel

theorem thin_minor {u v w b c : Coeff}
    (p : Thin u) (q : Thin v) (r : Thin w) (s : Thin b) (t : Thin c) :
    minor u v w b c = (0,0) ∨ clears (minor u v w b c) := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,rfl⟩ := q
  obtain ⟨k,rfl⟩ := r
  obtain ⟨l,rfl⟩ := s
  obtain ⟨m,rfl⟩ := t
  exact table i j k l m

variable {R : Type*} [CommRing R]

def ev (t : R) (a : Coeff) := (a.1 : R) + a.2*t

theorem ev_mul {t : R} (eq : t^2 = 1+t) (a b : Coeff) :
    ev t (mul a b) = ev t a * ev t b := by
  simp only [ev,mul,Int.cast_add,Int.cast_mul]
  linear_combination - (a.2 : R)*b.2 * eq

theorem ev_minor {t : R} (eq : t^2 = 1+t) (u v w b c : Coeff) :
    ev t (minor u v w b c) =
    ev t u * ev t v * (ev t c - ev t b) + ev t w * (ev t u ^ 2 - ev t v ^ 2) := by
  have add (a b : Coeff) : ev t (a+b) = ev t a + ev t b := by simp [ev]; ring
  have sub (a b : Coeff) : ev t (a-b) = ev t a - ev t b := by simp [ev]; ring
  simp only [minor,add,sub,ev_mul eq,sq]

end CatLib.Frobenius.Tower.OrbitDegree.Golden
