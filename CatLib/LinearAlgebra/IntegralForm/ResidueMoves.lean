/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Logic.Relation
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Residue moves on lists of diagonal coefficients

A nonzero isotropic vector modulo a prime gives a sequence of elementary
changes reducing the number of coefficients divisible by that prime.
Multisets forget the order of the diagonal entries.
-/

@[expose] public section
namespace CatLib.IntegralForm

open Multiset

/-- One move between diagonal rational forms with integral entries. -/
inductive DiagonalMove : Multiset ℤ → Multiset ℤ → Prop
  | pair {a b : ℤ} (h : a + b ≠ 0) (s : Multiset ℤ) :
      DiagonalMove (a ::ₘ b ::ₘ s) ((a + b) ::ₘ (a * b * (a + b)) ::ₘ s)
  | mulSq {a k : ℤ} (hk : k ≠ 0) (s : Multiset ℤ) : DiagonalMove (a ::ₘ s) (a * k ^ 2 ::ₘ s)
  | divSq {a k : ℤ} (hk : k ≠ 0) (s : Multiset ℤ) : DiagonalMove (a * k ^ 2 ::ₘ s) (a ::ₘ s)
  | unit (s : Multiset ℤ) : DiagonalMove s (1 ::ₘ -1 ::ₘ s)
  | hyperbolic {a : ℤ} (ha : a ≠ 0) (s : Multiset ℤ) :
      DiagonalMove (a ::ₘ -a ::ₘ s) (1 ::ₘ -1 ::ₘ s)
  | expand {a : ℤ} (ha : a ≠ 0) (s : Multiset ℤ) :
      DiagonalMove (1 ::ₘ -1 ::ₘ s) (a ::ₘ -a ::ₘ s)

/-- A sequence of moves. -/
abbrev DiagonalMoves : Multiset ℤ → Multiset ℤ → Prop := Relation.ReflTransGen DiagonalMove

/-- Further entries do not disturb a move. -/
theorem DiagonalMove.add_right {s t : Multiset ℤ} (h : DiagonalMove s t) (r : Multiset ℤ) :
    DiagonalMove (s + r) (t + r) := by
  cases h <;> simp only [cons_add]
  · exact .pair ‹_› _
  · exact .mulSq ‹_› _
  · exact .divSq ‹_› _
  · exact .unit _
  · exact .hyperbolic ‹_› _
  · exact .expand ‹_› _

/-- Further entries do not disturb a sequence of moves. -/
theorem DiagonalMoves.add_right {s t : Multiset ℤ} (h : DiagonalMoves s t) (r : Multiset ℤ) :
    DiagonalMoves (s + r) (t + r) :=
  h.lift (· + r) fun _ _ h => h.add_right r

/-- All entries may be multiplied by one non-zero integer. -/
theorem DiagonalMoves.map_mul {s t : Multiset ℤ} (h : DiagonalMoves s t) {c : ℤ} (hc : c ≠ 0) :
    DiagonalMoves (s.map (c * ·)) (t.map (c * ·)) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    refine ih.trans ?_
    cases h with
    | @pair a b hab r =>
      simp only [map_cons]
      refine (Relation.ReflTransGen.single (DiagonalMove.pair (a := c * a) (b := c * b)
        (by rw [← mul_add]; exact mul_ne_zero hc hab) _)).tail ?_
      have := DiagonalMove.divSq (a := c * (a * b * (a + b))) hc (c * (a + b) ::ₘ r.map (c * ·))
      rw [cons_swap, cons_swap (c * (a * b * (a + b)))] at this
      convert this using 3 <;> ring
    | @mulSq a k hk r =>
      simp only [map_cons, ← mul_assoc]
      exact .single (.mulSq hk _)
    | @divSq a k hk r =>
      simp only [map_cons, ← mul_assoc]
      exact .single (.divSq hk _)
    | unit r =>
      simp only [map_cons, mul_one, mul_neg]
      exact (Relation.ReflTransGen.single (.unit _)).tail (.expand hc _)
    | @hyperbolic a ha r =>
      simp only [map_cons, mul_one, mul_neg]
      exact (Relation.ReflTransGen.single (.hyperbolic (mul_ne_zero hc ha) _)).tail (.expand hc _)
    | @expand a ha r =>
      simp only [map_cons, mul_one, mul_neg]
      exact (Relation.ReflTransGen.single (.hyperbolic hc _)).tail (.expand (mul_ne_zero hc ha) _)

/-- The integer is non-zero and all its prime divisors are less than `p`. -/
def IsSmoothBelow (p : ℕ) (k : ℤ) : Prop := k.natAbs ∈ Nat.smoothNumbers p

/-- A smooth integer is non-zero. -/
theorem IsSmoothBelow.ne_zero {p : ℕ} {k : ℤ} (h : IsSmoothBelow p k) : k ≠ 0 :=
  Int.natAbs_ne_zero.1 (Nat.ne_zero_of_mem_smoothNumbers h)

/-- Products of smooth integers are smooth. -/
theorem IsSmoothBelow.mul {p : ℕ} {a b : ℤ} (ha : IsSmoothBelow p a) (hb : IsSmoothBelow p b) :
    IsSmoothBelow p (a * b) := by
  rw [IsSmoothBelow, Int.natAbs_mul]
  exact Nat.mul_mem_smoothNumbers ha hb

/-- Minus a smooth integer is smooth. -/
theorem IsSmoothBelow.neg {p : ℕ} {a : ℤ} (ha : IsSmoothBelow p a) : IsSmoothBelow p (-a) := by
  rwa [IsSmoothBelow, Int.natAbs_neg]

/-- Non-zero integers less than `p` in absolute value are smooth. -/
theorem isSmoothBelow_of_lt {p : ℕ} {k : ℤ} (h0 : k ≠ 0) (h : |k| < p) : IsSmoothBelow p k :=
  Nat.mem_smoothNumbers_of_lt (Int.natAbs_pos.2 h0)
    (by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)

/-- `p a` may be replaced by `p b` at the cost of entries whose prime divisors are below `p`. -/
def SmoothReplace (p : ℕ) (a b : ℤ) : Prop :=
  ∃ S : Multiset ℤ, (∀ x ∈ S, IsSmoothBelow p x) ∧
    DiagonalMoves {(p : ℤ) * a} ((p : ℤ) * b ::ₘ S)

/-- Nothing need be done to keep an entry. -/
theorem SmoothReplace.refl (p : ℕ) (a : ℤ) : SmoothReplace p a a :=
  ⟨0, by simp, .refl⟩

/-- Replacements compose. -/
theorem SmoothReplace.trans {p : ℕ} {a b c : ℤ} (h : SmoothReplace p a b)
    (h' : SmoothReplace p b c) : SmoothReplace p a c := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨T, hT, h'⟩ := h'
  refine ⟨T + S, fun x hx => (Multiset.mem_add.1 hx).elim (hT x) (hS x), h.trans ?_⟩
  simpa [cons_add] using h'.add_right S

/-- A replacement may be multiplied by a smooth integer. -/
theorem SmoothReplace.mul_left {p : ℕ} {a b c : ℤ} (h : SmoothReplace p a b)
    (hc : IsSmoothBelow p c) : SmoothReplace p (c * a) (c * b) := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨S.map (c * ·), fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact hc.mul (hS y hy)
  · simpa [mul_left_comm c (p : ℤ)] using h.map_mul hc.ne_zero

/-- Congruent smooth cofactors whose difference is `p` times a smooth integer. -/
theorem smoothReplace_of_sub {p : ℕ} (hp : p ≠ 0) {a b l : ℤ} (h : a - b = p * l)
    (ha : IsSmoothBelow p a) (hb : IsSmoothBelow p b) (hl : IsSmoothBelow p l) :
    SmoothReplace p a b := by
  have hp' : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp
  refine ⟨{l, -(a * b * l)}, ?_, ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl)
    exacts [hl, ((ha.mul hb).mul hl).neg]
  have hs : (p : ℤ) * a + -(p * b) = l * p ^ 2 := by linear_combination (p : ℤ) * h
  have hne : (p : ℤ) * a + -(p * b) ≠ 0 := hs ▸ mul_ne_zero hl.ne_zero (pow_ne_zero 2 hp')
  have h2 := DiagonalMove.pair hne ({(p : ℤ) * b} : Multiset ℤ)
  have h3 : (p : ℤ) * a * -(p * b) * (p * a + -(p * b)) = -(a * b * l) * ((p : ℤ) ^ 2) ^ 2 := by
    rw [hs]; ring
  rw [h3, hs] at h2
  refine ((Relation.ReflTransGen.single (DiagonalMove.unit _)).tail
    (DiagonalMove.expand (mul_ne_zero hp' hb.ne_zero) _)).trans ?_
  rw [show ((p : ℤ) * b ::ₘ -((p : ℤ) * b) ::ₘ {(p : ℤ) * a}) =
      (p : ℤ) * a ::ₘ -((p : ℤ) * b) ::ₘ {(p : ℤ) * b} by
    simp only [← Multiset.cons_zero]
    rw [cons_swap ((p : ℤ) * b), cons_swap ((p : ℤ) * b) ((p : ℤ) * a),
      cons_swap (-((p : ℤ) * b))]]
  refine (Relation.ReflTransGen.single h2).trans ?_
  refine ((Relation.ReflTransGen.single (DiagonalMove.divSq hp' _))).trans ?_
  rw [cons_swap]
  refine ((Relation.ReflTransGen.single (DiagonalMove.divSq (pow_ne_zero 2 hp') _))).trans ?_
  rw [show (-(a * b * l) ::ₘ l ::ₘ {(p : ℤ) * b}) = (p : ℤ) * b ::ₘ ({l, -(a * b * l)} :
      Multiset ℤ) by
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
    rw [cons_swap (-(a * b * l)), cons_swap (-(a * b * l)), cons_swap l]]

/-- Every smooth cofactor may be replaced by one less than `p` in absolute value. -/
theorem exists_smoothReplace_lt {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : IsSmoothBelow p a) :
    ∃ b : ℤ, IsSmoothBelow p b ∧ |b| < p ∧ (p : ℤ) ∣ a - b ∧ SmoothReplace p a b := by
  induction hn : a.natAbs using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hlt : |a| < p
    · exact ⟨a, ha, hlt, by simp, .refl p a⟩
    rw [Int.abs_eq_natAbs, not_lt, Nat.cast_le] at hlt
    obtain ⟨q, hq, r, hr⟩ : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ a := by
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show a.natAbs ≠ 1 by
        have := hp.two_le; omega)
      exact ⟨q, hq, Int.natCast_dvd.2 hqd⟩
    subst hr
    have hqs : IsSmoothBelow p q :=
      Nat.mem_smoothNumbers_of_dvd ha (by simp [Int.natAbs_mul])
    have hqp : q < p := by
      have := Nat.mem_smoothNumbers'.1 hqs q hq (by simp)
      exact this
    have hrs : IsSmoothBelow p r :=
      Nat.mem_smoothNumbers_of_dvd ha (by simp [Int.natAbs_mul])
    obtain ⟨k, hk, hklt, hkd, hkr⟩ := ih r.natAbs (by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 hrs.ne_zero) hq.one_lt) hrs rfl
    obtain ⟨c, hc, hdiv⟩ : ∃ c, |c| < (p : ℤ) ∧ (p : ℤ) ∣ (q : ℤ) * k - c := by
      refine ⟨(q * k) % p, ?_, Int.dvd_self_sub_emod⟩
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      rw [abs_of_nonneg (Int.emod_nonneg _ hp0.ne')]
      exact Int.emod_lt_of_pos _ hp0
    have hndvd : ∀ x : ℤ, IsSmoothBelow p x → ¬(p : ℤ) ∣ x := fun x hx hd =>
      absurd (Nat.mem_smoothNumbers'.1 hx p hp (Int.natCast_dvd.1 hd)) (lt_irrefl p)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hndvd _ (hqs.mul hk) (by simpa using hdiv)
    have hcs := isSmoothBelow_of_lt hc0 hc
    have hcd : (p : ℤ) ∣ q * r - c := by
      have := dvd_add (hkd.mul_left (q : ℤ)) hdiv
      rwa [mul_sub, sub_add_sub_cancel] at this
    refine ⟨c, hcs, hc, hcd, (hkr.mul_left hqs).trans ?_⟩
    obtain ⟨l, hl⟩ := hdiv
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [mul_zero, sub_eq_zero] at hl
      rw [hl]
      exact .refl p c
    refine smoothReplace_of_sub hp.ne_zero hl (hqs.mul hk) hcs (isSmoothBelow_of_lt hl0 ?_)
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 : (q : ℤ) * |k| ≤ ((p : ℤ) - 1) * (p - 1) :=
      mul_le_mul (by omega) (by omega) (abs_nonneg k) (by omega)
    have h2 : (p : ℤ) * |l| < p * p :=
      calc (p : ℤ) * |l| = |(q : ℤ) * k - c| := by rw [hl, abs_mul, abs_of_pos hp0]
        _ ≤ |(q : ℤ) * k| + |c| := abs_sub _ _
        _ < p * p := by rw [abs_mul, Nat.abs_cast]; nlinarith
    exact lt_of_mul_lt_mul_left h2 hp0.le

/-- `p a` is replaced by `p b` when `b` is a residue of a square multiple of `a`. -/
theorem smoothReplace_residue {p : ℕ} (hp : p.Prime) {a b k : ℤ} (ha : IsSmoothBelow p a)
    (hb0 : b ≠ 0) (hb : |b| < p) (hk0 : k ≠ 0) (hk : |k| < p) (h : (p : ℤ) ∣ a * k ^ 2 - b) :
    SmoothReplace p a b := by
  have hks := isSmoothBelow_of_lt hk0 hk
  have hbs := isSmoothBelow_of_lt hb0 hb
  have hak : IsSmoothBelow p (a * k ^ 2) := ha.mul (by rw [sq]; exact hks.mul hks)
  have hsq : SmoothReplace p a (a * k ^ 2) := ⟨0, by simp, by
    simpa [mul_assoc] using
      Relation.ReflTransGen.single (DiagonalMove.mulSq (a := (p : ℤ) * a) hk0 0)⟩
  obtain ⟨c, hcs, hclt, hcd, hc⟩ := exists_smoothReplace_lt hp hak
  refine (hsq.trans hc).trans ?_
  obtain ⟨l, hl⟩ : (p : ℤ) ∣ c - b := by simpa using dvd_sub h hcd
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [mul_zero, sub_eq_zero] at hl
    rw [hl]
    exact .refl p b
  refine smoothReplace_of_sub hp.ne_zero hl hcs hbs (isSmoothBelow_of_lt hl0 ?_)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : (p : ℤ) * |l| < p * 2 :=
    calc (p : ℤ) * |l| = |c - b| := by rw [hl, abs_mul, abs_of_pos hp0]
      _ ≤ |c| + |b| := abs_sub _ _
      _ < p * 2 := by linarith
  exact (lt_of_mul_lt_mul_left h2 hp0.le).trans_le hp2

/-- Moves that replace every entry, one after another. -/
theorem diagonalMoves_map {f : ℤ → ℤ} {s : Multiset ℤ}
    (h : ∀ x ∈ s, DiagonalMoves {x} {f x}) : DiagonalMoves s (s.map f) := by
  induction s using Multiset.induction_on with
  | empty => exact .refl
  | cons a s ih =>
    have h1 := (h a (mem_cons_self a s)).add_right s
    have h2 := (ih fun x hx => h x (mem_cons_of_mem hx)).add_right {f a}
    rw [singleton_add, singleton_add] at h1
    rw [add_comm, singleton_add, add_comm, singleton_add] at h2
    rw [map_cons]
    exact h1.trans h2

/-- An entry with prime divisors at most `p` becomes, up to a square, one in which `p` occurs at
most once. -/
theorem exists_squareReduced {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : IsSmoothBelow (p + 1) x) :
    ∃ y, DiagonalMoves {x} {y} ∧
      (IsSmoothBelow p y ∨ ∃ a, IsSmoothBelow p a ∧ y = p * a) := by
  induction hn : x.natAbs using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hstep : ∀ {a : ℤ}, IsSmoothBelow (p + 1) a → ¬(p : ℤ) ∣ a → IsSmoothBelow p a :=
      fun {a} ha hpa => Nat.mem_smoothNumbers'.2 fun q hq hqa =>
        lt_of_le_of_ne (Nat.lt_succ_iff.1 (Nat.mem_smoothNumbers'.1 ha q hq hqa))
          fun e => hpa (Int.natCast_dvd.2 (e ▸ hqa))
    by_cases hd : (p : ℤ) ∣ x
    · obtain ⟨a, rfl⟩ := hd
      have ha : IsSmoothBelow (p + 1) a :=
        Nat.mem_smoothNumbers_of_dvd hx (by simp [Int.natAbs_mul])
      by_cases hda : (p : ℤ) ∣ a
      · obtain ⟨b, rfl⟩ := hda
        have hb : IsSmoothBelow (p + 1) b :=
          Nat.mem_smoothNumbers_of_dvd hx
            (by simp [Int.natAbs_mul, dvd_mul_left, ← mul_assoc])
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        obtain ⟨y, hy, hy'⟩ := ih b.natAbs (by
          rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, ← mul_assoc]
          exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 hb.ne_zero)
            (Nat.one_lt_mul_iff.2 ⟨hp.pos, hp.pos, Or.inl hp.one_lt⟩)) hb rfl
        refine ⟨y, Relation.ReflTransGen.trans ?_ hy, hy'⟩
        rw [show (p : ℤ) * (p * b) = b * (p : ℤ) ^ 2 by ring]
        exact .single (.divSq hp0 0)
      · exact ⟨p * a, .refl, Or.inr ⟨a, hstep ha hda, rfl⟩⟩
    · exact ⟨x, .refl, Or.inl (hstep hx hd)⟩

/-- An isotropic vector modulo `p` of the cofactors lowers the number of multiples of `p`. -/
theorem exists_moves_fewer_multiples {p : ℕ} [Fact p.Prime] {B : Multiset (ℤ × ZMod p)}
    {S : Multiset ℤ} (hB : ∀ x ∈ B, IsSmoothBelow p x.1) (hS : ∀ x ∈ S, IsSmoothBelow p x)
    (hne : ∃ x ∈ B, x.2 ≠ 0) (h0 : (B.map fun x => (x.1 : ZMod p) * x.2 ^ 2).sum = 0) :
    ∃ B' S' : Multiset ℤ, (∀ x ∈ B', IsSmoothBelow p x) ∧ (∀ x ∈ S', IsSmoothBelow p x) ∧
      DiagonalMoves (B.map (fun x => (p : ℤ) * x.1) + S) (B'.map ((p : ℤ) * ·) + S') ∧
      card B' < card B := by
  induction hn : B.countP (fun x => x.2 ≠ 0) using Nat.strong_induction_on generalizing B S with
  | _ n ih =>
    have hp : p.Prime := Fact.out
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hcast : ∀ {a : ℤ}, IsSmoothBelow p a → (a : ZMod p) ≠ 0 := fun {a} ha hd =>
      absurd (Nat.mem_smoothNumbers'.1 ha p hp
        (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 hd))) (lt_irrefl p)
    obtain ⟨⟨a, c⟩, hx, hc⟩ := hne
    obtain ⟨B₁, rfl⟩ := exists_cons_of_mem hx
    obtain ⟨⟨b, d⟩, hy, hd⟩ : ∃ y ∈ B₁, y.2 ≠ 0 := by
      by_contra! hz
      refine mul_ne_zero (hcast (hB _ hx)) (pow_ne_zero 2 hc) ?_
      rw [map_cons, sum_cons] at h0
      rwa [Multiset.sum_eq_zero fun t ht => ?_, add_zero] at h0
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ht
      simp [hz y hy]
    obtain ⟨B₂, rfl⟩ := exists_cons_of_mem hy
    simp only [forall_mem_cons] at hB
    obtain ⟨ha, hb, hB₂⟩ := hB
    simp only [map_cons, sum_cons] at h0
    -- representatives of `a c²` and `b d²` with opposite signs
    let k₁ : ℤ := ((a : ZMod p) * c ^ 2).val
    let k₂ : ℤ := (((b : ZMod p) * d ^ 2).val : ℤ) - p
    have h₁ : 0 < k₁ ∧ k₁ < p ∧ (k₁ : ZMod p) = a * c ^ 2 := by
      refine ⟨?_, Int.ofNat_lt.2 (ZMod.val_lt _), by simp [k₁]⟩
      exact Int.natCast_pos.2 <| Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.2
        (mul_ne_zero (hcast ha) (pow_ne_zero 2 hc)))
    have h₂ : k₂ < 0 ∧ -(p : ℤ) < k₂ ∧ (k₂ : ZMod p) = b * d ^ 2 := by
      have hlt := ZMod.val_lt ((b : ZMod p) * d ^ 2)
      have hpos : 0 < ((b : ZMod p) * d ^ 2).val := Nat.pos_of_ne_zero
        ((ZMod.val_eq_zero _).not.2 (mul_ne_zero (hcast hb) (pow_ne_zero 2 hd)))
      exact ⟨by simp only [k₂]; omega, by simp only [k₂]; omega, by simp [k₂]⟩
    have hres : ∀ {a k : ℤ} {c : ZMod p}, IsSmoothBelow p a → c ≠ 0 → k ≠ 0 → |k| < p →
        (k : ZMod p) = a * c ^ 2 → SmoothReplace p a k := by
      intro a k c ha hc hk hkp hkc
      refine smoothReplace_residue hp ha hk hkp (k := c.val) ?_ ?_ ?_
      · exact_mod_cast (ZMod.val_eq_zero c).not.2 hc
      · rw [Nat.abs_cast]; exact_mod_cast ZMod.val_lt c
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [hkc]
    have hk₁ := isSmoothBelow_of_lt h₁.1.ne' (p := p) (by rw [abs_of_pos h₁.1]; exact h₁.2.1)
    have hk₂ := isSmoothBelow_of_lt h₂.1.ne (p := p) (by rw [abs_of_neg h₂.1]; linarith [h₂.2.1])
    obtain ⟨S₁, hS₁, hm₁⟩ := hres (k := k₁) ha hc h₁.1.ne'
      (by rw [abs_of_pos h₁.1]; exact h₁.2.1) h₁.2.2
    obtain ⟨S₂, hS₂, hm₂⟩ := hres (k := k₂) hb hd h₂.1.ne
      (by rw [abs_of_neg h₂.1]; linarith [h₂.2.1]) h₂.2.2
    have hS' : ∀ x ∈ S₁ + S₂ + S, IsSmoothBelow p x := by
      intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact (Multiset.mem_add.1 hx).elim (hS₁ x) (hS₂ x)
      · exact hS x hx
    have hm : DiagonalMoves
        (((a, c) ::ₘ (b, d) ::ₘ B₂).map (fun x => (p : ℤ) * x.1) + S)
        ((p : ℤ) * k₁ ::ₘ (p : ℤ) * k₂ ::ₘ
          (B₂.map (fun x => (p : ℤ) * x.1) + (S₁ + S₂ + S))) := by
      have e1 := hm₁.add_right ((p : ℤ) * b ::ₘ (B₂.map (fun x => (p : ℤ) * x.1) + S))
      have e2 := hm₂.add_right ((p : ℤ) * k₁ ::ₘ (B₂.map (fun x => (p : ℤ) * x.1) + S₁ + S))
      rw [map_cons, map_cons]
      simp only [← singleton_add] at e1 e2 ⊢
      convert e1.trans (by convert e2 using 1; abel) using 1 <;> abel
    by_cases hs : k₁ + k₂ = 0
    · refine ⟨B₂.map Prod.fst, 1 ::ₘ -1 ::ₘ (S₁ + S₂ + S), ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact hB₂ y hy
      · simp only [forall_mem_cons]
        have h1 : IsSmoothBelow p 1 := isSmoothBelow_of_lt one_ne_zero
          (by rw [abs_one]; exact_mod_cast hp.one_lt)
        exact ⟨h1, h1.neg, hS'⟩
      · refine hm.trans ?_
        rw [show k₂ = -k₁ by linarith, mul_neg, Multiset.map_map,
          Multiset.add_cons, Multiset.add_cons]
        exact .single (.hyperbolic (mul_ne_zero hp0 h₁.1.ne') _)
      · simp only [card_map, card_cons]; omega
    · have hks : IsSmoothBelow p (k₁ + k₂) := isSmoothBelow_of_lt hs
        (abs_lt.2 ⟨by linarith [h₁.1, h₂.2.1], by linarith [h₁.2.1, h₂.1]⟩)
      obtain ⟨B', S', hB', hS'', hm', hcard⟩ :=
        ih ((((k₁ + k₂, (1 : ZMod p)) ::ₘ (k₁ * k₂ * (k₁ + k₂), (0 : ZMod p)) ::ₘ B₂)).countP
            (fun x => x.2 ≠ 0)) (by
          rw [← hn]
          simp [hc, hd])
          (B := (k₁ + k₂, (1 : ZMod p)) ::ₘ (k₁ * k₂ * (k₁ + k₂), (0 : ZMod p)) ::ₘ B₂)
          (S := S₁ + S₂ + S) (by
            simp only [forall_mem_cons]
            exact ⟨hks, (hk₁.mul hk₂).mul hks, hB₂⟩) hS'
          ⟨_, mem_cons_self _ _, one_ne_zero⟩ (by
            simp only [map_cons, sum_cons, Int.cast_add, h₁.2.2, h₂.2.2, one_pow, mul_one,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
            rw [← h0, add_assoc]) rfl
      refine ⟨B', S', hB', hS'', (hm.trans ?_).trans hm', by simpa using hcard⟩
      simp only [map_cons, Multiset.cons_add]
      refine (Relation.ReflTransGen.single (DiagonalMove.pair
        (by rw [← mul_add]; exact mul_ne_zero hp0 hs) _)).trans ?_
      rw [← mul_add, show (p : ℤ) * k₁ * (p * k₂) * (p * (k₁ + k₂)) =
        (p : ℤ) * (k₁ * k₂ * (k₁ + k₂)) * (p : ℤ) ^ 2 by ring, Multiset.cons_swap,
        Multiset.cons_swap ((p : ℤ) * (k₁ + k₂))]
      exact .single (.divSq hp0 _)

end CatLib.IntegralForm
