/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:44:54 +08:00
-/
module

public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-! # Integer search for the perfect quartic case in rank five

For Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§14.1 (pp. 27–28), we use an alternative final obstruction. A residue of
the dimension ring and the three pairings of four roots give a small
integer search. The test below is reduced by the Lean kernel.

We write `A₂` for twice the sum of the roots, `J` for the pairing by an
involution and `v` for the sum of the other two pairings. Their difference
has square `δ`. In the noncyclic case this is a square in the integers,
and in the cyclic case we have the stronger Fourier estimate.
-/

@[expose] public section
namespace CatLib.RankFive.PerfectQuartic.Search

private def any (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => p (n+1) || any p n

private def checkPairings (f m J v A₂ : ℕ) : Bool :=
  let e := f-1
  let δ := v^2 + 16*m + 4*J*v - 2*A₂*e*m
  let L := f^2*m + 5*(4*J+2*v) - 5*e^2*m
  δ != 0 && δ + 4*J*v != 4*J^2 + v^2 && decide (100*δ ≤ L^2) &&
    (Nat.sqrt δ ^ 2 == δ || decide (15*e^2*m ≤ f^2*m + 15*(4*J+2*v)))

private def checkJ (f m t g v z j : ℕ) : Bool :=
  let w := t*j^2
  let J := g*j
  let r := Nat.sqrt ((w-4)*z)
  w % f == 4 % f && decide (4 ≤ w) && r^2 == (w-4)*z &&
    (checkPairings f m J v ((f-1)*J+r) || checkPairings f m J v ((f-1)*J-r))

private def checkV (f m t g u k : ℕ) : Bool :=
  let v := g*k
  let z := (f-1)^2*m - 4*v
  t*k^2 % f == 16 % f && decide (5*z ≤ f^2*m) &&
    any (checkJ f m t g v z) ((u-2*k)/4)

private def checkR (f m r : ℕ) : Bool :=
  let t := m / r^2
  let u := (f-1)^2*r
  m % r^2 == 0 && any (checkV f m t (t*r) u) (u/4)

private def checkM (f m : ℕ) : Bool :=
  m % f == 256 % f && any (checkR f m) m.sqrt

/-- The stronger trace estimate at codegree four gives a smaller cap. -/
def cap (f : ℕ) : ℕ := if f = 4 then 80000 else 250000

private def checkF (f : ℕ) : Bool :=
  decide (4 ≤ f) && any (checkM f) (cap f / f^4)

set_option maxHeartbeats 4000000 in
private theorem exhausted : any checkF 22 = false := by decide +kernel

/-- A system of necessary conditions on the three pairings and their
norms. Here `p = J²/m` and `q = v²/m`. -/
structure Bounds (f m J v A₂ δ p q : ℕ) : Prop where
  four : 4 ≤ f
  pos : 0 < m
  norm : m*f^4 ≤ cap f
  mres : m % f = 256 % f
  jpos : 0 < J
  vpos : 0 < v
  jbound : 4*J + 2*v ≤ (f-1)^2*m
  vbound : 4*v ≤ (f-1)^2*m
  psq : J^2 = m*p
  qsq : v^2 = m*q
  pres : p % f = 4 % f
  qres : q % f = 16 % f
  plow : 4 ≤ p
  involution : 5*((f-1)^2*m - 4*v) ≤ f^2*m
  roots : ∃ b : ℕ, (p-4)*((f-1)^2*m - 4*v) = b^2 ∧
    (A₂ = (f-1)*J+b ∨ A₂ = (f-1)*J-b)
  resolvent : δ + 2*A₂*(f-1)*m = v^2 + 16*m + 4*J*v
  nonzero : δ ≠ 0
  separated : δ + 4*J*v ≠ 4*J^2 + v^2
  weak : 100*δ ≤ (f^2*m + 5*(4*J+2*v) - 5*(f-1)^2*m)^2
  strong : (∃ a : ℕ, δ = a^2) ∨ 15*(f-1)^2*m ≤ f^2*m + 15*(4*J+2*v)

variable {f m J v A₂ δ p q : ℕ}

private theorem hit {t : ℕ → Bool} {a n : ℕ} (pos : 0 < a) (le : a ≤ n)
    (yes : t a = true) : any t n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [any, Bool.or_eq_true]
    by_cases h : a = n+1
    · exact .inl (h ▸ yes)
    · exact .inr (ih (by omega))

private theorem pairings (h : Bounds f m J v A₂ δ p q) :
    checkPairings f m J v A₂ = true := by
  simp only [checkPairings, ← h.resolvent, Nat.add_sub_cancel, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨h.nonzero, h.separated⟩, h.weak⟩, h.strong.imp_left ?_⟩
  rintro ⟨a, rfl⟩
  rw [Nat.sqrt_eq']

private theorem trace (h : Bounds f m J v A₂ δ p q) {t r j : ℕ}
    (jEq : J = t*r*j) (pj : p = t*j^2) :
    checkJ f m t (t*r) v ((f-1)^2*m-4*v) j = true := by
  obtain ⟨b, eb, ea⟩ := h.roots
  simp only [checkJ, ← jEq, ← pj, eb, Nat.sqrt_eq', Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨h.pres, h.plow⟩, trivial⟩, ?_⟩
  rcases ea with rfl | rfl
  · exact .inl (pairings h)
  · exact .inr (pairings h)

/-- The bounded search excludes all solutions. The auxiliary variables
`t,r,j,k` reduce the loop size using divisibility of the pairing squares by `m`. -/
private theorem no_solution (h : Bounds f m J v A₂ δ p q)
    {t r j k : ℕ} (rp : 0 < r) (rle : r*r ≤ m) (td : m / r^2 = t)
    (rd : m % r^2 = 0) (jp : 0 < j) (kp : 0 < k)
    (jl : j*4 ≤ (f-1)^2*r - 2*k) (kl : k*4 ≤ (f-1)^2*r)
    (jEq : J = t*r*j) (vEq : v = t*r*k) (pj : p = t*j^2) (qk : q = t*k^2) :
    False := by
  have fmax : f ≤ 22 := by
    apply Nat.le_of_not_lt
    intro gt
    have a := Nat.pow_le_pow_left (show 23 ≤ f by omega) 4
    have b := Nat.mul_le_mul_right (f^4) (show 1 ≤ m from h.pos)
    rw [Nat.one_mul] at b
    have n : cap f ≤ 250000 := by unfold cap; split <;> decide
    have := h.norm
    omega
  have fp : 0 < f := Nat.lt_of_lt_of_le (by decide) h.four
  suffices any checkF 22 = true by rw [exhausted] at this; contradiction
  apply hit fp fmax
  rw [checkF, Bool.and_eq_true]
  refine ⟨decide_eq_true h.four, hit h.pos ((Nat.le_div_iff_mul_le (Nat.pow_pos fp)).mpr h.norm) ?_⟩
  rw [checkM, Bool.and_eq_true]
  refine ⟨beq_iff_eq.mpr h.mres, hit rp (Nat.le_sqrt.mpr rle) ?_⟩
  simp only [checkR, td, Bool.and_eq_true, beq_iff_eq]
  refine ⟨rd, hit kp ((Nat.le_div_iff_mul_le (by decide)).mpr kl) ?_⟩
  simp only [checkV, ← vEq, ← qk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨h.qres, h.involution⟩, hit jp ((Nat.le_div_iff_mul_le (by decide)).mpr jl)
    (trace h jEq pj)⟩

/-- Take the common factor of `m` and the two pairings.
Its square is a multiple of `m`. -/
theorem Bounds.impossible (h : Bounds f m J v A₂ δ p q) : False := by
  let g := m.gcd (J.gcd v)
  have gm : g ∣ m := Nat.gcd_dvd_left _ _
  have gp := Nat.pos_of_dvd_of_pos gm h.pos
  have gm₂ : m ∣ g^2 := by
    dsimp [g]
    rw [← Nat.pow_gcd_pow, ← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _)
      (Nat.dvd_gcd ⟨_, h.psq⟩ ⟨_, h.qsq⟩)
  obtain ⟨r, mr⟩ := gm
  obtain ⟨t, gt⟩ := gm₂
  have eg : g = r*t := Nat.mul_left_cancel gp (by
    rw [← Nat.pow_two, gt, mr, Nat.mul_assoc])
  have em : m = t * r^2 := by rw [mr, eg]; ring
  have rp := Nat.pos_of_mul_pos_left (mr ▸ h.pos : 0 < g*r)
  have tp := Nat.pos_of_mul_pos_right (em ▸ h.pos : 0 < t*r^2)
  have rle : r*r ≤ m := by
    rw [em, ← Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ tp
  have gv : g ∣ J.gcd v := Nat.gcd_dvd_right _ _
  obtain ⟨j, je⟩ := Nat.dvd_trans gv (Nat.gcd_dvd_left J v)
  obtain ⟨k, ke⟩ := Nat.dvd_trans gv (Nat.gcd_dvd_right J v)
  have bound (l : ℕ) (hl : 4*(g*l) ≤ (f-1)^2*m) : l*4 ≤ (f-1)^2*r := by
    apply Nat.le_of_mul_le_mul_left _ gp
    rw [mr] at hl
    convert hl using 1 <;> ring
  have ratio (l w : ℕ) (hl : (g*l)^2 = m*w) : w = t*l^2 := by
    apply Nat.mul_left_cancel h.pos
    rw [← hl, em, eg]
    ring
  exact no_solution h rp rle (by rw [em, Nat.mul_div_cancel _ (Nat.pow_pos rp)])
    (by rw [em, Nat.mul_mod_left])
    (Nat.pos_of_mul_pos_left (je ▸ h.jpos : 0 < g*j))
    (Nat.pos_of_mul_pos_left (ke ▸ h.vpos : 0 < g*k))
    (by
      apply Nat.le_sub_of_add_le
      apply Nat.le_of_mul_le_mul_left _ gp
      have b := h.jbound
      rw [je, ke, mr] at b
      convert b using 1 <;> ring)
    (bound k (by rw [← ke]; exact h.vbound))
    (by rw [je, eg, Nat.mul_comm t r]) (by rw [ke, eg, Nat.mul_comm t r])
    (ratio j p (by rw [← je]; exact h.psq))
    (ratio k q (by rw [← ke]; exact h.qsq))

end CatLib.RankFive.PerfectQuartic.Search
