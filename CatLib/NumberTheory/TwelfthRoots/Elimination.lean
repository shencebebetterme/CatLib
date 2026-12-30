/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:31:54 +08:00
-/
module

public import CatLib.NumberTheory.TwelfthRoots.Cancellation

/-! # Certificates of polynomial consequences over a quadratic extension

A system can have arbitrarily many polynomial rows. A finite list encodes
a sum of monomial multiples of rows, which can prove a new identity or
exclude the system by deriving a positive integer. Both conclusions are
valid for every assignment of complex numbers to the unknowns and
either root of the specified monic quadratic.

The packing of multipliers is independent of the argument. The optional
decoder below uses four phase powers, two powers of the quadratic scalar,
and monomials of degree at most two. More general systems may choose
any decoder.
-/

@[expose] public section
namespace CatLib.TwelfthRoot
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000


namespace Term

/-- Two base-`radix` digits, with zero standing for an omitted variable. -/
def indices (radix n : ℕ) : List ℕ :=
  let tail := if n / radix = 0 then [] else [n / radix - 1]
  if n % radix = 0 then tail else (n % radix - 1) :: tail

def signed (n : ℕ) : ℤ :=
  if n % 2 = 0 then ↑(n / 2 + 1) else - ↑(n / 2 + 1)

/-- The low digits record two exponents and the presence of a monomial.
When present the monomial occupies two digits. The remaining high bits
encode a signed integer. -/
def multiplier (radix n : ℕ) : Term :=
  let m := n / 16
  let live := n / 8 % 2 == 1
  let span := radix * radix
  ⟨signed (if live then m / span else m), n % 4, n / 4 % 2,
    if live then indices radix (m % span) else []⟩

end Term

/-- Polynomial equations together with a choice of encoding for proofs.
The remainder modulo `stride` selects a row, the quotient a multiplier. -/
structure Equations where
  relation : Quadratic
  row : ℕ → Poly
  stride : ℕ
  weight : ℕ → Term

namespace Equations

variable (S : Equations)

structure Solution (d : ℂ) (f : ℕ → ℂ) : Prop where
  scalar : S.relation.Holds d
  zero : ∀ n, (S.row n).eval d f = 0

def term (n : ℕ) : Poly :=
  ⟨[S.weight (n / S.stride)]⟩ * S.row (n % S.stride)

def combination : List ℕ → Poly
  | [] => 0
  | n :: l => S.term n + combination l

def checks (p : Poly) (l : List ℕ) : Bool :=
  (S.combination l - p).cancels S.relation

namespace Solution
variable {S} {d : ℂ} {f : ℕ → ℂ} (u : S.Solution d f)
include u

theorem vanishes (l : List ℕ) : (S.combination l).eval d f = 0 := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [combination,Poly.eval_add,term,Poly.eval_mul,u.zero,ih,mul_zero,add_zero]

/-- Any accepted polynomial consequence vanishes at every solution. -/
theorem proves {p : Poly} {l : List ℕ} (h : S.checks p l) : p.eval d f = 0 := by
  have v := Poly.eval_eq_zero d f _ u.scalar _ h
  rw [Poly.eval_sub] at v
  exact (sub_eq_zero.mp v).symm.trans (u.vanishes l)

theorem contradiction {n : ℕ} {l : List ℕ}
    (h : S.checks (Poly.int (n+1)) l) : False := by
  have w := u.proves h
  rw [Poly.eval_int,Int.cast_add,Int.cast_one,Int.cast_natCast] at w
  exact (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0) w

end Solution

/-- An obstruction for one member of an indexed family of systems.
The claimed positive integer is recorded by its predecessor. -/
structure Obstruction where
  code : ℕ
  predecessor : ℕ
  terms : List ℕ

variable (family : ℕ → Equations)

def Obstruction.check (z : Obstruction) : Bool :=
  (family z.code).checks (Poly.int (z.predecessor + 1)) z.terms

def Excluded (codes : List ℕ) : Prop :=
  ∀ {i d f}, (family i).Solution d f → i ∉ codes

variable {family}

theorem check_entries {L : List Obstruction} (h : L.all (Obstruction.check family) = true) :
    Excluded family (L.map Obstruction.code) := by
  intro i d f u m
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  exact u.contradiction (List.all_eq_true.mp h v hv)

theorem Excluded.append {a b : List ℕ} (p : Excluded family a) (q : Excluded family b) :
    Excluded family (a ++ b) := fun u m => (List.mem_append.mp m).elim (p u) (q u)

end Equations
end CatLib.TwelfthRoot
