/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:44:12 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.PentagonTransport

/-! # Vertex translations for the two order-four near-group tables

An edge carrying an invertible object changes by the difference of
its endpoint marks. A triple of X labels changes the character indexing
its multiplicity. The corresponding change of basis has a phase in μ₈.
-/

@[expose] public section
namespace CatLib.NearGroupFour.Translation

abbrev Mark := Fin 4
variable (s : Shape)

def move (u v : Mark) (a : Label) : Label :=
  if a.val < 4 then Fin.ofNat 5 (s.minus (s.plus a.val u.val) v.val) else 4

theorem move_back : ∀ u v a, move s v u (move s u v a) = a := by
  cases s <;> decide +kernel

def edge (u v : Mark) : Label ≃ Label where
  toFun := move s u v
  invFun := move s v u
  left_inv := move_back s u v
  right_inv := move_back s v u

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def shift (v w : Mark) (a b c : Label) (i : ℕ) : ℕ :=
  if a = 4 ∧ b = 4 ∧ c = 4 then s.plus i (s.minus w.val v.val) else i

theorem in_range : ∀ (u v w : Mark) (a b c : Label) (i : Fin (rule s a b c)),
    shift s v w a b c i < rule s (edge s u v a) (edge s v w b) (edge s u w c) := by
  cases s <;> decide +kernel

theorem reverse_in_range : ∀ (u v w : Mark) (a b c : Label)
    (i : Fin (rule s (edge s u v a) (edge s v w b) (edge s u w c))),
    shift s w v a b c i < rule s a b c := by cases s <;> decide +kernel

theorem unshift : ∀ (v w : Mark) (a b c : Label) (i : Fin (rule s a b c)),
    shift s w v a b c (shift s v w a b c i) = i := by cases s <;> decide +kernel

theorem shift_back : ∀ (u v w : Mark) (a b c : Label)
    (i : Fin (rule s (edge s u v a) (edge s v w b) (edge s u w c))),
    shift s v w a b c (shift s w v a b c i) = i := by cases s <;> decide +kernel

def slot (u v w : Mark) (a b c : Label) :
    Fin (rule s a b c) ≃ Fin (rule s (edge s u v a) (edge s v w b) (edge s u w c)) where
  toFun i := ⟨_,in_range s u v w a b c i⟩
  invFun i := ⟨_,reverse_in_range s u v w a b c i⟩
  left_inv i := Fin.ext (unshift s v w a b c i)
  right_inv i := Fin.ext (shift_back s u v w a b c i)

/-- The trivalent phase for a triangle with at most one nonzero mark. -/
def exponent (u v w : Mark) (a b c : Label) (i : ℕ) : Fin 8 :=
  Fin.ofNat 8 <|
    if a.val < 4 then if b.val < 4 then 0 else 8 - s.pair w.val a.val
    else if b.val < 4 then 8 - s.pair u.val b.val
    else if c.val < 4 then s.pair v.val c.val
    else 8 + s.pair u.val i + s.quad w.val - s.pair w.val i

def action {R : Type} [AddCommMonoid R] (A : Arithmetic R) :
    (A.symbols s).Relabeling Mark (Fin 8) := ⟨edge s,slot s,exponent s⟩

end CatLib.NearGroupFour.Translation
