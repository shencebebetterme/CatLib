/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:21:12 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.PowerSequence
public import CatLib.HopfAlgebra.HigherIndicators.Winding

/-! # Permutations and powers attached to sequences of positive integers -/

@[expose] public section
noncomputable section
namespace CatLib.Sweedler
open HigherIndicator.Words
open scoped Fin.NatCast

namespace Sequence

def digit (n r : ℕ) (hn : 0 < n) (h : Nat.Coprime r n) : Index :=
  letI : NeZero n := ⟨hn.ne'⟩
  ⟨n, winding h⟩

theorem digit_eq {n r n' r' : ℕ} {hn hn' h h'} (e : n = n') (f : r = r') :
    digit n r hn h = digit n' r' hn' h' := by subst n'; subst r'; rfl

theorem digit_one (n : ℕ) (hn h) : digit n 1 hn h = ⟨n, Equiv.refl _⟩ := by
  let : NeZero n := ⟨hn.ne'⟩
  refine congrArg (Index.mk n) (Equiv.ext fun i => ?_)
  change i * (↑(1 : ℕ) : Fin n) = i
  simp

/-- One digit of radix a/gcd(a,b) and multiplier b/gcd(a,b).
The first argument is the running gcd, the second the next original entry. -/
def step (a b : ℕ+) : Index :=
  digit (a.val / (a.gcd b).val) (b.val / (a.gcd b).val)
    (Nat.div_pos (Nat.gcd_le_left b a.pos) (a.gcd b).pos)
    (Nat.coprime_div_gcd_div_gcd (m := a.val) (n := b.val) (a.gcd b).pos).symm

theorem step_scale (a b c : ℕ+) : step (c*a) (c*b) = step a b := by
  apply digit_eq
  all_goals rw [scale_gcd, PNat.mul_coe, PNat.mul_coe, Nat.mul_div_mul_left _ _ c.pos]

theorem step_last (a c : ℕ+) : step (c*a) c = ⟨a.val, Equiv.refl _⟩ := by
  rw [← digit_one a.val a.pos (Nat.coprime_one_left _)]
  apply digit_eq
  · rw [PNat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right c a), PNat.mul_coe,
      Nat.mul_div_cancel_left _ c.pos]
  · rw [PNat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right c a), Nat.div_self c.pos]

def encodeFrom (a : ℕ+) : List ℕ+ → Index
  | [] => ⟨a.val, Equiv.refl _⟩
  | b :: t => step a b * encodeFrom (a.gcd b) t

def encode (s : Sequence) : Index :=
  match s.entries with
  | [] => 1
  | a :: l => encodeFrom a l

theorem encodeFrom_degree (a : ℕ+) (l : List ℕ+) : (encodeFrom a l).degree = a.val := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    change a.val / (a.gcd b).val * (encodeFrom (a.gcd b) l).degree = a.val
    rw [ih, PNat.gcd_coe, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem encode_degree (s : Sequence) : (encode s).degree = s.head.val := by
  obtain ⟨_ | ⟨a,l⟩⟩ := s
  · rfl
  · exact encodeFrom_degree a l

theorem encode_append (a c : ℕ+) (s t : List ℕ+) :
    encodeFrom (c*a) (s.map (c * ·) ++ c :: t) = encodeFrom a s * encodeFrom c t := by
  induction s generalizing a with
  | nil =>
    simp [encodeFrom, step_last, PNat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right c a)]
  | cons b s ih => simp [encodeFrom, scale_gcd, step_scale, ih, mul_assoc]

/-- KSZ §1.5. The monoid product reverses the digit blocks while applying
the coprime multiplier within each block. -/
def permutation : Sequence →* Index where
  toFun := encode
  map_one' := rfl
  map_mul' s t := by
    obtain ⟨_ | ⟨a,l⟩⟩ := s
    · exact (one_mul _).symm
    obtain ⟨_ | ⟨b,r⟩⟩ := t
    · exact (congrArg encode (mul_one _)).trans (mul_one _).symm
    exact encode_append a b l r

theorem permutation_pair (a b : ℕ+) (h : Nat.Coprime b.val a.val) :
    permutation ⟨[a,b]⟩ = digit a.val b.val a.pos h := by
  change step a b * encodeFrom (a.gcd b) [] = _
  have e : a.gcd b = 1 := Subtype.ext h.symm
  have w : encodeFrom (a.gcd b) [] = 1 := by rw [e]; rfl
  rw [w, mul_one]
  apply digit_eq <;> simp [e]

variable (k : Type*) [CommSemiring k] {H : Type*} [Semiring H] [Bialgebra k H]

def act (s : Sequence) : H →ₗ[k] H := (permutation s).act k

theorem act_mul (s t : Sequence) (x : H) : act k (s*t) x = act k t (act k s x) := by
  rw [act, map_mul]
  exact Index.act_mul _ _ _

theorem act_single (a : ℕ+) (x : H) :
    act k ⟨[a]⟩ x = (WithConv.toConv (LinearMap.id : H →ₗ[k] H) ^ a.val).ofConv x :=
  power_id x

theorem act_pair (a b : ℕ+) (h : Nat.Coprime b.val a.val) (x : H) :
    act k ⟨[a,b]⟩ x = power k (winding h) x := by
  rw [act, permutation_pair a b h]; rfl

end Sequence
end CatLib.Sweedler
