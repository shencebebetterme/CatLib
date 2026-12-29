/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:19:37 +08:00
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # A shortest vector in a cyclic cubic order

In the three real embeddings of a cyclic cubic order, the projection
off the rational line is a triangular lattice. A shortest nonzero
projection and its rotate form a basis. We use this to prove the
discriminant divisibility in Palcoux, hexagon:2611.00986v3, Lemma 2.2
(pp. 3–4), for degree three.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicCubic

abbrev Triple := Fin 3 → ℝ

def turn (x : Triple) : Triple := ![x 1, x 2, x 0]

def tr (x : Triple) : ℝ := x 0 + x 1 + x 2

def middle (x : Triple) : ℝ := x 0 * x 1 + x 1 * x 2 + x 2 * x 0

def norm (x : Triple) : ℝ := x 0 * x 1 * x 2

def alternant (x : Triple) : ℝ := (x 0 - x 1) * (x 1 - x 2) * (x 2 - x 0)

/-- The squared length of the projection, scaled by 3/2. -/
def spread (x : Triple) : ℝ := tr x ^ 2 - 3 * middle x

theorem spread_formula (x : Triple) :
    2 * spread x = (x 0 - x 1)^2 + (x 1 - x 2)^2 + (x 2 - x 0)^2 := by
  unfold spread tr middle
  ring

theorem spread_nonneg (x : Triple) : 0 ≤ spread x := by
  linarith only [spread_formula x, sq_nonneg (x 0 - x 1),
    sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0)]

theorem spread_zero (x : Triple) (h : spread x = 0) :
    x 0 = x 1 ∧ x 1 = x 2 := by
  have hv : (x 0 - x 1)^2 = 0 ∧ (x 1 - x 2)^2 = 0 := by
    constructor <;> linarith only [h,spread_formula x,sq_nonneg (x 0 - x 1),
      sq_nonneg (x 1 - x 2),sq_nonneg (x 2 - x 0)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hv.1),sub_eq_zero.mp (sq_eq_zero_iff.mp hv.2)⟩

/-- Integral data supplied by a full orbit of real embeddings. -/
structure Order extends Subring Triple where
  turns {x : Triple} : x ∈ toSubring → turn x ∈ toSubring
  trace_int {x : Triple} : x ∈ toSubring → ∃ a : ℤ, tr x = a
  middle_int {x : Triple} : x ∈ toSubring → ∃ b : ℤ, middle x = b
  norm_int {x : Triple} : x ∈ toSubring → ∃ n : ℤ, norm x = n
  alternant_int {x : Triple} : x ∈ toSubring → ∃ a : ℤ, alternant x = a
  nonsingular {x : Triple} : x ∈ toSubring → 0 < spread x → norm x ≠ 0 ∧ alternant x ≠ 0
  fixed {x : Triple} : x ∈ toSubring → x 0 = x 1 → ∃ a : ℤ, x = a

namespace Order


/-- Closure under rotations plus the integrality of constant vectors
supplies every integral invariant, including the signed denominator
of the power basis. -/
def ofSubring (S : Subring Triple) (rot : ∀ x ∈ S, turn x ∈ S)
    (fix : ∀ x ∈ S, x 0 = x 1 → ∃ n : ℤ, x = n)
    (nz : ∀ x ∈ S, x 0 = 0 → x = 0) : Order where
  toSubring := S
  turns := fun h => rot _ h
  fixed := fun h => fix _ h
  trace_int {x} h := by
    have a := rot _ h
    obtain ⟨n,e⟩ := fix _ (S.add_mem (S.add_mem h a) (rot _ a)) (by simp [turn]; ring!)
    exact ⟨n,congrFun e 0⟩
  middle_int {x} h := by
    have a := rot _ h
    have b := rot _ a
    obtain ⟨n,e⟩ := fix _ (S.add_mem (S.add_mem (S.mul_mem h a) (S.mul_mem a b))
      (S.mul_mem b h)) (by simp [turn]; ring!)
    exact ⟨n,congrFun e 0⟩
  norm_int {x} h := by
    have a := rot _ h
    obtain ⟨n,e⟩ := fix _ (S.mul_mem (S.mul_mem h a) (rot _ a)) (by simp [turn]; ring!)
    exact ⟨n,congrFun e 0⟩
  alternant_int {x} h := by
    have a := rot _ h
    have b := rot _ a
    obtain ⟨n,e⟩ := fix _ (S.mul_mem (S.mul_mem (S.sub_mem h a) (S.sub_mem a b))
      (S.sub_mem b h)) (by simp [turn]; ring!)
    exact ⟨n,congrFun e 0⟩
  nonsingular {x} h p := by
    have z : x ≠ 0 := by
      rintro rfl
      simp [spread,tr,middle] at p
    have z₁ : x 0 ≠ x 1 := by
      intro he
      obtain ⟨n,rfl⟩ := fix _ h he
      simp [spread,tr,middle] at p
      linarith
    have nz' {y : Triple} (hy : y ∈ S) (i : Fin 3) (e : y i = 0) : y = 0 := by
      fin_cases i
      · exact nz _ hy e
      · have u := nz _ (rot _ hy) e
        funext i
        fin_cases i
        · exact congrFun u 2
        · exact congrFun u 0
        · exact congrFun u 1
      · have u := nz _ (rot _ (rot _ hy)) e
        funext i
        fin_cases i
        · exact congrFun u 1
        · exact congrFun u 2
        · exact congrFun u 0
    have neq (i : Fin 3) : (x - turn x) i ≠ 0 :=
      fun e => z₁ (sub_eq_zero.mp (congrFun (nz' (S.sub_mem h (rot _ h)) i e) 0))
    exact ⟨mul_ne_zero (mul_ne_zero (fun e => z (nz' h 0 e)) (fun e => z (nz' h 1 e)))
      (fun e => z (nz' h 2 e)),mul_ne_zero (mul_ne_zero (neq 0) (neq 1)) (neq 2)⟩

variable (O : Order)

theorem spread_nat {x : Triple} (hx : x ∈ O.toSubring) : ∃ n : ℕ, spread x = n := by
  obtain ⟨a,ta⟩ := O.trace_int hx
  obtain ⟨b,mb⟩ := O.middle_int hx
  let n := a^2 - 3*b
  have e : spread x = (n:ℝ) := by rw [spread,ta,mb]; simp [n]
  have p : 0 ≤ n := by exact_mod_cast (e ▸ spread_nonneg x : (0 : ℝ) ≤ n)
  exact ⟨n.toNat,e.trans (by rw [← Int.cast_natCast,Int.toNat_of_nonneg p])⟩

/-- A shortest projected vector. -/
structure Minimal (x : Triple) : Prop where
  mem : x ∈ O.toSubring
  pos : 0 < spread x
  least : ∀ y ∈ O.toSubring, 0 < spread y → spread x ≤ spread y

theorem exists_minimal {w : Triple} (hw : w ∈ O.toSubring) (p : 0 < spread w) :
    ∃ x : Triple, O.Minimal x := by
  classical
  let P (n : ℕ) := ∃ x ∈ O.toSubring, 0 < spread x ∧ spread x = n
  have h : ∃ n, P n := by
    obtain ⟨n,e⟩ := O.spread_nat hw
    exact ⟨n,w,hw,p,e⟩
  obtain ⟨x,m,v,e⟩ := Nat.find_spec h
  refine ⟨x,m,v,fun y hy py => ?_⟩
  obtain ⟨a,b⟩ := O.spread_nat hy
  rw [e,b]
  exact_mod_cast Nat.find_min' h (show P a from ⟨y,hy,py,b⟩)

end Order

/-- Orthogonal projection onto the plane perpendicular to the rational line. -/
def paired (x y : Triple) : ℝ :=
  (x 0 - x 2) * (y 0 - y 1) + (x 1 - x 2) * (y 1 - y 2)

private theorem hex_bound (a b : ℝ) (pa : |a| ≤ 1/2) (pb : |b| ≤ 1/2) :
    a^2 - a*b + b^2 < 1 := by
  have ha : a^2 ≤ 1/4 := by nlinarith [sq_le_sq.mpr (show |a| ≤ |(1:ℝ)/2| by simpa using pa)]
  have hb : b^2 ≤ 1/4 := by nlinarith [sq_le_sq.mpr (show |b| ≤ |(1:ℝ)/2| by simpa using pb)]
  linarith only [ha,hb,sq_nonneg (a+b)]

/-- Coordinates in the basis of one short vector and its cyclic rotate,
with arbitrary constant component. -/
def combine (x : Triple) (a b c : ℝ) : Triple := fun i => a + b*x i + c*turn x i

theorem combine_spread (x : Triple) (a b c : ℝ) :
    spread (combine x a b c) = spread x * (b^2 - b*c + c^2) := by
  simp [combine,turn,spread,tr,middle]
  ring

private theorem real_span {x : Triple} (p : 0 < spread x) (y : Triple) :
    ∃ a b c : ℝ, y = combine x a b c := by
  let b := paired x y / spread x
  let c := ((x 1 - x 2) * (y 0 - y 2) - (x 0 - x 2) * (y 1 - y 2)) / spread x
  refine ⟨y 2 - b*x 2 - c*x 0,b,c,?_⟩
  funext i
  fin_cases i <;> simp [combine,turn,b,c,paired] <;> field_simp
  all_goals unfold spread tr middle; ring

namespace Order.Minimal

variable {O : Order} {x : Triple} (m : O.Minimal x)

include m in
/-- Rounding both nonconstant coordinates leaves a vector shorter than
the minimum, so the remainder is a rational integer. -/
theorem span {y : Triple} (hy : y ∈ O.toSubring) :
    ∃ a b c : ℤ, y = combine x a b c := by
  obtain ⟨a,b,c,e⟩ := real_span m.pos y
  let u := round b
  let v := round c
  let w := y - u • x - v • turn x
  have mem : w ∈ O.toSubring :=
    O.toSubring.sub_mem (O.toSubring.sub_mem hy (O.toSubring.zsmul_mem m.mem _))
      (O.toSubring.zsmul_mem (O.turns m.mem) _)
  have hw : w = combine x a (b-u) (c-v) := by
    funext i
    simp only [w,e,combine,Pi.sub_apply,Pi.mul_apply,Pi.intCast_apply,zsmul_eq_mul]
    ring
  have lt : spread w < spread x := by
    rw [hw,combine_spread]
    exact mul_lt_of_lt_one_right m.pos (hex_bound _ _ (abs_sub_round b) (abs_sub_round c))
  have zero := le_antisymm (not_lt.mp (fun h => lt.not_ge (m.least w mem h))) (spread_nonneg w)
  obtain ⟨n,hn⟩ := O.fixed mem (spread_zero w zero).1
  refine ⟨n,u,v,?_⟩
  funext i
  have z := congrFun hn i
  simp only [w,Pi.sub_apply,Pi.mul_apply,Pi.intCast_apply,zsmul_eq_mul] at z
  unfold combine
  linarith only [z]

include m in
theorem spread_multiple {y : Triple} (hy : y ∈ O.toSubring) :
    ∃ n : ℤ, spread y = spread x * n := by
  obtain ⟨a,b,c,rfl⟩ := m.span hy
  exact ⟨b^2 - b*c + c^2, by rw [combine_spread]; push_cast; rfl⟩

open Matrix

include m in
/-- The norm of a diagonal Gram matrix is divisible by the square of
the minimum. This is the discriminant bound for any number of columns. -/
theorem gram {I : Type*} [Fintype I] (d : I → Triple)
    (mem : ∀ i, d i ∈ O.toSubring) (D : Triple)
    (diag : ∀ i j, ∑ u, d u i * d u j = if i = j then D i else 0) :
    ∃ n : ℤ, norm D = spread x ^ 2 * n := by
  choose a b c h using fun i => m.span (mem i)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => ![1,x i,turn x i]
  let B : Matrix (Fin 3) I ℤ := Matrix.of fun i j => ![a j,b j,c j] i
  let f := Int.castRingHom ℝ
  have dm : M.det = - spread x := by
    simp [Matrix.det_fin_three,M,turn,spread,tr,middle]
    ring
  have prod (i : Fin 3) (u : I) : (M * B.map f) i u = d u i := by
    rw [h u]
    simp [M,B,Matrix.mul_apply,Fin.sum_univ_three,combine,f]
    ring
  have mm : (M * B.map f) * (M * B.map f)ᵀ = diagonal D := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,prod,diag,Matrix.diagonal_apply]
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (B.map f),
    show (B.map f)ᵀ = Bᵀ.map f from rfl,← Matrix.map_mul] at mm
  have det := congrArg Matrix.det mm
  rw [det_mul,det_mul,det_transpose,dm,← RingHom.mapMatrix_apply,← RingHom.map_det,
    det_diagonal,Fin.prod_univ_three] at det
  refine ⟨(B * Bᵀ).det,?_⟩
  unfold norm
  rw [← det]
  simp only [f, Int.coe_castRingHom]
  ring

end Order.Minimal
theorem discriminant (x : Triple) :
    (27 * norm x - 9 * tr x * middle x + 2 * tr x ^ 3)^2 +
      27 * alternant x ^ 2 = 4 * spread x ^ 3 := by
  unfold norm tr middle alternant spread
  unfold tr middle
  ring

private theorem small_discriminant (a b n d : ℤ) (ha : -1 ≤ a ∧ a ≤ 1)
    (nz : n ≠ 0) (dp : 0 < d) (lim : 0 < a^2 - 3*b ∧ a^2 - 3*b ≤ 12)
    (disc : (27*n - 9*a*b + 2*a^3)^2 + 27*d^2 = 4*(a^2 - 3*b)^3) :
    a^2 - 3*b = 7 ∨ a^2 - 3*b = 9 := by
  have aa : a^2 ≤ 1 := by nlinarith
  have an := sq_nonneg a
  obtain ⟨pa,qa⟩ := ha
  have hb : -4 ≤ b ∧ b ≤ 0 := by omega
  have u := pow_le_pow_left₀ lim.1.le lim.2 3
  have hd : d ≤ 16 := by nlinarith only [u,disc,sq_nonneg (27*n - 9*a*b + 2*a^3)]
  have w : -83 ≤ 27*n - 9*a*b + 2*a^3 ∧ 27*n - 9*a*b + 2*a^3 ≤ 83 := by
    constructor <;> nlinarith only [u,disc,sq_nonneg d]
  have hn : -4 ≤ n ∧ n ≤ 4 := by
    interval_cases a <;> norm_num at w <;> omega
  have check : ∀ i : Fin 3, ∀ j : Fin 5, ∀ k : Fin 9, ∀ l : Fin 16,
      let x : ℤ := i.val - 1
      let y : ℤ := j.val - 4
      let z : ℤ := k.val - 4
      let v : ℤ := l.val + 1
      z ≠ 0 → x^2 - 3*y ≤ 12 →
      (27*z - 9*x*y + 2*x^3)^2 + 27*v^2 = 4*(x^2 - 3*y)^3 →
      x^2 - 3*y = 7 ∨ x^2 - 3*y = 9 := by decide +kernel
  have h := check ⟨(a+1).toNat,by omega⟩ ⟨(b+4).toNat,by omega⟩
    ⟨(n+4).toNat,by omega⟩ ⟨(d-1).toNat,by omega⟩
  dsimp only at h
  rw [show ((a+1).toNat:ℤ)-1 = a by omega, show ((b+4).toNat:ℤ)-4 = b by omega,
    show ((n+4).toNat:ℤ)-4 = n by omega,show ((d-1).toNat:ℤ)+1 = d by omega] at h
  exact h nz lim.2 disc

namespace Order
variable (O : Order)

/-- The only positive spreads up to twelve are seven and nine. -/
theorem spread_gap {x : Triple} (hx : x ∈ O.toSubring) (p : 0 < spread x) :
    spread x = 7 ∨ spread x = 9 ∨ 12 < spread x := by
  by_cases h : 12 < spread x
  · exact .inr (.inr h)
  obtain ⟨v,hv⟩ := O.trace_int hx
  let k := (v+1) / 3
  let y := x - (k : Triple)
  have hy : y ∈ O.toSubring := O.toSubring.sub_mem hx (by simp)
  have ty : tr y = ((v-3*k:ℤ):ℝ) := by
    simp only [y,tr,Pi.sub_apply,Pi.intCast_apply]
    push_cast
    unfold tr at hv
    linarith
  have sy : spread y = spread x := by
    simp only [y,spread,tr,middle,Pi.sub_apply,Pi.intCast_apply]
    ring
  rw [← sy] at p
  obtain ⟨b,mb⟩ := O.middle_int hy
  obtain ⟨n,nn⟩ := O.norm_int hy
  obtain ⟨d,dd⟩ := O.alternant_int hy
  have nz : n ≠ 0 := fun e => (O.nonsingular hy p).1 (by rw [nn,e,Int.cast_zero])
  have dz : d ≠ 0 := fun e => (O.nonsingular hy p).2 (by rw [dd,e,Int.cast_zero])
  have hs : spread x = (((v-3*k)^2 - 3*b:ℤ):ℝ) := by
    rw [← sy,spread,ty,mb]; push_cast; rfl
  have bounds : 0 < (v-3*k)^2 - 3*b ∧ (v-3*k)^2 - 3*b ≤ 12 := by
    rw [sy,hs] at p
    rw [hs] at h
    exact_mod_cast And.intro p (le_of_not_gt h)
  have e := discriminant y
  rw [ty,mb,nn,dd,sy,hs] at e
  have w := small_discriminant (v-3*k) b n |d| (by unfold k; omega)
    nz (abs_pos.mpr dz) bounds (by rw [sq_abs]; exact_mod_cast e)
  rw [hs]
  exact w.elim (fun b => .inl (by exact_mod_cast b))
    (fun b => .inr (.inl (by exact_mod_cast b)))
end Order
namespace Order.Minimal

variable {O : Order} {x : Triple} (m : O.Minimal x)

include m in
/-- A cyclic cubic power basis has index divisible by the minimum. -/
theorem alternant_multiple {y : Triple} (hy : y ∈ O.toSubring) :
    ∃ n : ℤ, alternant y = spread x * n := by
  obtain ⟨a,b,c,e⟩ := m.span hy
  obtain ⟨p,q,r,f⟩ := m.span (O.toSubring.mul_mem hy hy)
  refine ⟨c*q-b*r,?_⟩
  have det : alternant y =
      (y 1 - y 0) * ((y*y) 2 - (y*y) 0) - (y 2 - y 0) * ((y*y) 1 - (y*y) 0) := by
    simp only [alternant,Pi.mul_apply]
    ring
  rw [det,f,e]
  simp [combine,turn,spread,tr,middle]
  ring

include m in
/-- For a minimum of nine, a nonconstant column with first entry above
two has a length gap or a nonzero trace divisible by three. -/
theorem nine_column (h : spread x = 9) {y : Triple} (hy : y ∈ O.toSubring)
    (p : 0 < spread y) (large : 2 < y 0) :
    45 ≤ 4*spread y + (tr y)^2 := by
  have low := m.least y hy p
  rcases O.spread_gap hy p with e|e|e
  · linarith
  · obtain ⟨a,t⟩ := O.trace_int hy
    obtain ⟨b,v⟩ := O.middle_int hy
    have g : (3*y 0 - tr y)^2 + 3*(y 1 - y 2)^2 = 4*spread y := by
      unfold spread tr middle
      ring
    have u : 0 < tr y := by
      by_contra! z
      nlinarith only [g, e, sq_nonneg (y 1 - y 2),show 6 < 3*y 0 - tr y by linarith]
    have ia : a^2 - 3*b = 9 := by
      have b := e
      rw [spread,t,v] at b
      exact_mod_cast b
    have pa : 0 < a := by exact_mod_cast (t ▸ u : 0 < (a : ℝ))
    have ge : 3 ≤ a := by
      by_contra! eq
      interval_cases a <;> norm_num at ia <;> omega
    have z : (3:ℝ) ≤ tr y := t.symm ▸ (by exact_mod_cast ge : (3:ℝ) ≤ (a:ℝ))
    nlinarith
  · linarith [sq_nonneg (tr y)]

end Order.Minimal
end CatLib.CyclicCubic
