/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:35:40 +08:00
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integral obstruction from a quadratic pair of character rows

To treat the rational codegree cases of S. Palcoux, *Grothendieck rings
of complex fusion categories: rank 5*, §12.2, use moments of a single
simple object. Remove the three complementary rows from moments zero
through three, and clear denominators. The remaining two nodes differ
by an integer multiple of the square root of the field discriminant.
Their moment determinant recovers the square of this difference. Its
only undetermined input is an integer fusion coefficient, so a failed
congruence suffices to exclude the column.
-/

@[expose] public section
namespace CatLib.RankFive.Quadratic

/-- The integral equation `p n² + q n + r = w b²`. -/
structure Curve where
  p : ℤ
  q : ℤ
  r : ℤ
  w : ℤ

namespace Curve

variable (a : Curve)

def Point (n b : ℤ) := a.p*n^2 + a.q*n + a.r = a.w*b^2

def content : ℤ := (a.p.gcd (a.q.gcd (a.r.gcd a.w) : ℤ) : ℤ)

def primitive : Curve :=
  ⟨a.p / a.content,a.q / a.content,a.r / a.content,a.w / a.content⟩

theorem Point.primitive {a : Curve} {n b : ℤ} (h : a.Point n b) (ne : a.p ≠ 0) :
    a.primitive.Point n b := by
  have hp : a.content ∣ a.p := Int.gcd_dvd_left ..
  have t : a.content ∣ (a.q.gcd (a.r.gcd a.w : ℤ) : ℤ) := Int.gcd_dvd_right ..
  have hq : a.content ∣ a.q := t.trans (Int.gcd_dvd_left ..)
  have u : a.content ∣ (a.r.gcd a.w : ℤ) := t.trans (Int.gcd_dvd_right ..)
  have hr : a.content ∣ a.r := u.trans (Int.gcd_dvd_left ..)
  have hw : a.content ∣ a.w := u.trans (Int.gcd_dvd_right ..)
  apply mul_right_cancel₀ (show a.content ≠ 0 from ne_zero_of_dvd_ne_zero ne hp)
  change (a.p / a.content * n^2 + a.q / a.content * n + a.r / a.content) * a.content =
    a.w / a.content * b^2 * a.content
  rw [add_mul, add_mul, mul_right_comm, mul_right_comm (a.q / _), mul_right_comm (a.w / _),
    Int.ediv_mul_cancel hp, Int.ediv_mul_cancel hq, Int.ediv_mul_cancel hr,
    Int.ediv_mul_cancel hw]
  exact h

def rulesOut (m : ℕ) : Bool :=
  decide (0 < m) && (List.range m).all fun n =>
    (List.range m).all fun b =>
      decide ((a.p*n^2 + a.q*n + a.r) % m ≠ (a.w*b^2) % m)

private theorem lift_mod (k : ℤ) {m : ℕ} (pos : 0 < m) :
    ∃ n ∈ List.range m, (n : ℤ) ≡ k [ZMOD m] := by
  have mp : 0 < (m : ℤ) := by exact_mod_cast pos
  have low := Int.emod_nonneg k mp.ne'
  have high := Int.emod_lt_of_pos k mp
  refine ⟨(k % m).toNat,List.mem_range.mpr (by omega),?_⟩
  rw [Int.toNat_of_nonneg low]
  exact Int.mod_modEq _ _

theorem Point.permits {a : Curve} {n b : ℤ} (h : a.Point n b) (m : ℕ) :
    a.rulesOut m ≠ true := by
  intro e
  rw [rulesOut,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨x,hx,cx⟩ := lift_mod n e.1
  obtain ⟨y,hy,cy⟩ := lift_mod b e.1
  have denied := of_decide_eq_true ((List.all_eq_true.mp (List.all_eq_true.mp e.2 x hx)) y hy)
  have lhs : a.p*x^2 + a.q*x + a.r ≡ a.p*n^2 + a.q*n + a.r [ZMOD m] :=
    ((Int.ModEq.rfl.mul (cx.pow 2)).add (Int.ModEq.rfl.mul cx)).add Int.ModEq.rfl
  have rhs : a.w*y^2 ≡ a.w*b^2 [ZMOD m] := Int.ModEq.rfl.mul (cy.pow 2)
  unfold Point at h
  rw [h] at lhs
  exact denied (lhs.trans rhs.symm)

end Curve

/-- For weights with common denominator `L`, the moments are `S,A,B,Ln−C`. -/
structure Moments where
  L : ℤ
  S : ℤ
  A : ℤ
  B : ℤ
  C : ℤ

namespace Moments
variable (m : Moments) (c : ℕ)

def gram := m.S*m.B - m.A^2

def equation : Curve :=
  let k := m.S*m.C + m.A*m.B
  let l := m.S*m.L
  ⟨l^2, -2*k*l - 4*m.gram*m.A*m.L,
    k^2 + 4*m.gram*(m.A*m.C + m.B^2), (c : ℤ)*m.gram^2⟩

def Admits := 0 < m.gram ∧ (m.equation c).p ≠ 0 ∧
  ∃ n b, (m.equation c).Point n b

def rejects (mods : List ℕ) : Bool :=
  decide (m.gram ≤ 0) || mods.any (m.equation c).primitive.rulesOut

theorem Admits.permits {m : Moments} {c : ℕ} (h : m.Admits c) (mods : List ℕ) :
    m.rejects c mods ≠ true := by
  rintro e
  rcases h with ⟨p,ne,n,b,a⟩
  rw [rejects,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at e
  rcases e with g|⟨u,_,g⟩
  · exact p.not_ge g
  · exact (a.primitive ne).permits u g

/-- The determinant identities use no restriction on the sign of the second node. -/
theorem admits {x y p q : ℝ} (hp : 0 < p) (hq : 0 < q) (l : 0 < m.L)
    (ne : x ≠ y) {n b : ℤ} (gap : (x-y)^2 = (c : ℝ)*(b : ℝ)^2)
    (h₀ : (m.S : ℝ) = p + q)
    (h₁ : (m.A : ℝ) = p*x + q*y)
    (h₂ : (m.B : ℝ) = p*x^2 + q*y^2)
    (h₃ : (m.L : ℝ)*n - m.C = p*x^3 + q*y^3) :
    m.Admits c := by
  have g : (m.gram : ℝ) = p*q*(x-y)^2 := by
    simp only [gram,Int.cast_sub,Int.cast_mul,Int.cast_pow,h₀,h₁,h₂]
    ring
  have pos : 0 < m.gram := by
    exact_mod_cast (g.symm ▸ mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) :
      0 < (m.gram : ℝ))
  have sp : 0 < m.S := by exact_mod_cast (h₀ ▸ add_pos hp hq : 0 < (m.S : ℝ))
  refine ⟨pos, pow_ne_zero _ (mul_pos sp l).ne', n, b, ?_⟩
  have first : (m.S : ℝ)*(m.L*n - m.C) - m.A*m.B = (x+y)*m.gram := by
    rw [h₀,h₁,h₂,h₃,g]
    ring
  have second : (m.A : ℝ)*(m.L*n - m.C) - m.B^2 = x*y*m.gram := by
    rw [h₁,h₂,h₃,g]
    ring
  have disc : ((m.S : ℝ)*(m.L*n - m.C) - m.A*m.B)^2 -
      4*m.gram*((m.A : ℝ)*(m.L*n - m.C) - m.B^2) = c*(m.gram : ℝ)^2*b^2 := by
    rw [first,second]
    linear_combination (m.gram : ℝ)^2 * gap
  have w : (m.S*(m.L*n-m.C)-m.A*m.B)^2 - 4*m.gram*(m.A*(m.L*n-m.C)-m.B^2) =
      (c : ℤ)*m.gram^2*b^2 := by exact_mod_cast disc
  unfold Curve.Point equation
  dsimp only
  linear_combination w

end Moments
end CatLib.RankFive.Quadratic
