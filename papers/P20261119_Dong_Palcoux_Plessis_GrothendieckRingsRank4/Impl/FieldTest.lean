/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.NormTest

/-! # Ordinary codegree field and d-number tests of Lemma 12.1 -/

@[expose] public section

namespace Papers.Rank4

/-- A monic integral factor of degree at most four, in descending order. -/
inductive Factor where
  | lin (a : ℤ)
  | quad (a b : ℤ)
  | cub (a b c : ℤ)
  | quart (q : Coefficients)
  deriving DecidableEq, Repr

def factorQuadratic (a b : ℤ) : List Factor :=
  match (quadraticEntries (-a) b).head? with
  | none => [.quad a b]
  | some r => [.lin (-r), .lin (a+r)]

def factorCubic (a b c : ℤ) : List Factor :=
  let roots := traceDomain ⟨a,b,c,0⟩
  match roots.find? (fun r => decide (((r+a)*r+b)*r+c=0)) with
  | none => [.cub a b c]
  | some r => .lin (-r) :: factorQuadratic (a+r) (b+(a+r)*r)

/-- Products of two monic quadratics with the specified first trace. -/
def quadraticSplits (q : Coefficients) (u : ℤ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let v := -q.cubic-u
  let b := q.quadratic-u*v
  ((quadraticEntries b q.constant).filter
    (fun c => decide (u*(b-c) + v*c = -q.linear))).map
    (fun c => ((-u,c),(-v,b-c)))

/-- Split off a linear factor when available. Otherwise the only proper
factorization of a quartic is a quadratic pair. The trace ranges use positivity
of the roots of the ordinary Casimir matrix. -/
def factorQuartic (q : Coefficients) : List Factor :=
  match (traceDomain q).find? (fun r => decide (q.evalInt r = 0)) with
  | some r =>
    let a := q.cubic+r
    let b := q.quadratic+a*r
    .lin (-r) :: factorCubic a b (q.linear+b*r)
  | none =>
    match ((traceDomain q).flatMap (quadraticSplits q)).head? with
    | some ((a,b),(c,d)) => factorQuadratic a b ++ factorQuadratic c d
    | none => [.quart q]

/-- The coefficient divisibilities for the minimal polynomial of a d-number.
The last coefficient divides its own power and needs no separate test. -/
def Factor.dNumber : Factor → Bool
  | .lin _ => true
  | .quad a b => decide (b ∣ a^2)
  | .cub a b c => decide (c ∣ a^3 ∧ c^2 ∣ b^3)
  | .quart q => decide (q.constant ∣ q.cubic^4 ∧ q.constant^2 ∣ q.quadratic^4 ∧
                          q.constant^3 ∣ q.linear^4)

/-- Positive nonsquare discriminants determine the same quadratic field
when their product is a square. -/
def admissibleField (F : List Factor) : Bool :=
  match F with
  | [.quart _] => true
  | _ =>
    let discs := F.filterMap (fun | .quad a b => some (a^2-4*b) | _ => none)
    (F.all (fun | .lin _ | .quad .. => true | _ => false)) &&
      match discs with
      | [] => false
      | d :: ds => decide (0 < d) && ds.all (fun e =>
          let z := Int.sqrt (d*e)
          decide (0 < e ∧ z*z = d*e))

end Papers.Rank4
