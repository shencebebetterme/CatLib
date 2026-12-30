/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:48:33 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Expansion

/-! # Tetrahedral moves on the four active channels

Pair both incoming indices before recording a coefficient. Then the two
one-vacuum pentagons rotate the four labels by 3-cycles, with scalar
weights. These are even permutations. There is no reflection assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open scoped Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {M : Matrices} {t : ℂ}


def w (M : Matrices) (a b c : Copy) : ℂ := M.mark a (some b) (some c)
def cell (M : Matrices) (t : ℂ) (a b c d : Copy) : ℂ :=
  M.F a b (M.mate t c) (M.mate t d)

namespace Normal

local notation "π" => M.mate t
variable (s : M.Normal t)
include s

theorem turnR (i j k l : Copy) :
    M.β (π k) * (M.w (π k) (π l) l * M.p t (π l) * M.cell t i j k l) =
      M.act (π k) i * (M.w (π k) i (π i) * M.p t i) *
        (M.w i (π k) (π i) * M.w i j l * M.cell t j l k i) := by
  have e := s.laws.reduceSquare (some (π k)) none none (some i) (some j) (some l)
  expand_slots s at e
  exact e

theorem turnS (i j k l : Copy) :
    M.cell t i j k l * (M.w i j (π j) * M.q t (π j) * M.β i) =
      M.act (π k) i * (M.w (π k) (π l) (π j) * M.w (π k) i k * M.cell t i k l j) *
        (M.w i (π k) k * M.q t k) := by
  have e := s.laws.reduceSquare (some (π k)) (some (π l)) (some (π j)) (some i) none none
  expand_slots s at e
  exact e

theorem parity {i j k l : Copy} (nz : M.F i j k l ≠ 0) :
    (i.1 ^^ j.1) = (k.1 ^^ l.1) := by
  exact (show ∀ i j k l : Copy, linked (some k) (some l) (some i) (some j) →
    (i.1 ^^ j.1) = (k.1 ^^ l.1) by decide +kernel)
      i j k l (s.laws.triple_support _ _ _ _ nz)

theorem slide_cell {i j k l : Copy} (nz : M.F i j k l ≠ 0) :
    M.χ k * M.χ l = M.phase (some k) (some l) * M.phase (some i) (some j) *
      (M.χ i * M.χ j) := by
  have e := s.laws.reducePass (some k) (some l) (some i) (some j)
  simp only [Fintype.sum_option,s.laws.slide_none_right,s.laws.slide_none_left,
    Option.some_ne_none,ite_false,go,Option.isSome_some,ite_true,s.slide_eq,ite_mul,mul_ite,
    mul_zero,zero_mul,zero_add,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,
    full] at e
  apply mul_right_cancel₀ nz
  rw [mul_assoc,e]
  ac_rfl

end Normal
end CatLib.RankFour.TwoDTwo.Matrices
