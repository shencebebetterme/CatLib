/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Casimir
public import Mathlib.Data.Int.Sqrt

/-! # The degree and constant term test of Lemma 12.1

For a positive-rooted quartic, the trace of any integral monic factor lies
between zero and the total trace. A linear divisor determines its cubic
complement. For a quadratic pair, fixing the two traces determines the sum
and product of the two constant terms. This avoids general polynomial
factorization in the signed census.
-/

@[expose] public section

namespace Papers.Rank4

/-- The integral solutions of `x*(s-x)=p`. -/
def quadraticEntries (s p : ℤ) : List ℤ :=
  let d := Int.sqrt (s*s - 4*p)
  [(s+d)/2, (s-d)/2].filter (fun x => decide (x*(s-x) = p))

theorem mem_quadraticEntries {x s p : ℤ} :
    x ∈ quadraticEntries s p ↔ x*(s-x) = p := by
  simp only [quadraticEntries, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hd : s*s-4*p = (2*x-s)*(2*x-s) := by linarith only [h]
  rw [hd, Int.sqrt_eq, ← Int.abs_eq_natAbs]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases le_total 0 (2*x-s) with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega

def Coefficients.evalInt (q : Coefficients) (x : ℤ) : ℤ :=
  (((x + q.cubic)*x + q.quadratic)*x + q.linear)*x + q.constant

/-- The degree and absolute norm of a monic factor. -/
abbrev NormKey := ℕ × ℕ

def traceDomain (q : Coefficients) : List ℤ :=
  (List.range ((-q.cubic).toNat+1)).map Int.ofNat

/-- The degrees and absolute constant terms of nonconstant factors.
The signed and ordinary Casimir polynomials have positive real roots. -/
def divisorKeys (q : Coefficients) : List NormKey :=
  let s := -q.cubic
  let smaller := (traceDomain q).flatMap fun u =>
    let linear := if 0 < u ∧ q.evalInt u = 0 then
      [(1, u.natAbs), (3, (q.constant/u).natAbs)] else []
    let v := s-u
    let b := q.quadratic-u*v
    let quadratics := (quadraticEntries b q.constant).filter
      (fun c => decide (u*(b-c) + v*c = -q.linear))
    linear ++ quadratics.map (fun c => (2,c.natAbs))
  (4,q.constant.natAbs) :: smaller

/-- All norm inequalities imposed by the indicated distinguished signed factor. -/
def dominatesNorms (e : NormKey) (required : List NormKey) : Bool :=
  required.all fun f => decide (f.2^e.1 ∣ e.2^f.1)

/-- Existence of a possible signed global codegree at the level of absolute norms. -/
def jointNormTest (ordinary signed : Coefficients) : Bool :=
  let F := divisorKeys ordinary
  let G := divisorKeys signed
  G.any fun e => dominatesNorms e (F ++ G)

theorem jointNormTest_iff (ordinary signed : Coefficients) :
    jointNormTest ordinary signed = true ↔
      ∃ e ∈ divisorKeys signed, ∀ f ∈ divisorKeys ordinary ++ divisorKeys signed,
        f.2 ^ e.1 ∣ e.2 ^ f.1 := by
  simp only [jointNormTest, dominatesNorms, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq]

end Papers.Rank4
