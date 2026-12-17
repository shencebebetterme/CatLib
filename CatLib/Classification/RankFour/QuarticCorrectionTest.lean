/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:45:54 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrectionSum
public import Mathlib.Tactic.NormNum.IsSquare

/-! # Abelian quartic correction outside the exceptional field

The invariant partition into pairs yields integer parameters z and a square
discriminant product. The two possible values of k are computed before the
rational bound is tested. Excluding linear factors at the positive divisors
of the norm suffices for this estimate.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside

def Coefficients.evalInt (P : Coefficients) (x : ℤ) : ℤ :=
  (((x-P.t)*x+P.s)*x-P.k)*x+P.h

/-- The square class shared by the two discriminants over the pair field,
the norm-four divisibilities, and the exclusion of integral roots. -/
def Coefficients.pairConstraints (P : Coefficients) (z : ℤ) : Prop :=
  let A := P.t^2-4*P.s+4*z
  let B := z^2-4*P.h
  let J := P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h
  let δ := if A > 0 then A else B
  0 < P.k ∧ 16*P.k ≤ P.t^3 ∧
  (P.h ≠ 4 ∨ P.t%2=0 ∧ P.s%2=0 ∧ P.k%4=0) ∧
  0 < P.t^2-2*P.s-2*z ∧ 0 < J ∧ (IsSquare J ∨ IsSquare (J*δ)) ∧
  P.evalInt 1 ≠ 0 ∧ P.evalInt 2 ≠ 0 ∧ P.evalInt 4 ≠ 0

instance (P : Coefficients) (z : ℤ) : Decidable (P.pairConstraints z) := by
  unfold Coefficients.pairConstraints
  dsimp only
  infer_instance

def estimate (P : Coefficients) : Prop :=
  P.total-min (weight (lower P 8 0 1)) (weight (1:ℚ)) < 17/20

instance (P : Coefficients) : Decidable (estimate P) := by unfold estimate; infer_instance

def testK (t s h z k : ℤ) : Bool :=
  let P : Coefficients := ⟨t,s,k,h⟩
  if P.pairConstraints z then decide (estimate P) else true

def testS (t z s h : ℕ) : Bool :=
  let A : ℤ := (t:ℤ)^2-4*s+4*z
  let B : ℤ := (z:ℤ)^2-4*h
  let u := Int.sqrt (A*B)
  if 0 ≤ A ∧ 0 ≤ B ∧ u^2=A*B then
    testK t s h z (((t:ℤ)*z+u)/2) && testK t s h z (((t:ℤ)*z-u)/2)
  else true

def testZ (t h z : ℕ) : Bool :=
  let upper := min (3*t^2/8) ((t^2+4*z)/4)
  (List.range (upper-z)).all fun i => testS t z (z+i+1) h

def testBlock (t j : ℕ) : Bool :=
  (List.range 8).all fun b =>
    let z := 8*j+b
    if z≤t^2/4 then [1,4].all fun h =>
      if h=4 ∧ t%2≠0 then true else testZ t h z
    else true

def Blocks (t n : ℕ) := ∀ j < n, testBlock t j = true
def CheckedThrough (n : ℕ) := ∀ t < n, Blocks t (t^2/4/8+1)

theorem initialTrace : CheckedThrough 0 := by intro t ht; omega
theorem firstBlock (t : ℕ) : Blocks t 0 := by intro j hj; omega

theorem nextBlock {t j : ℕ} (h : Blocks t j) (step : testBlock t j = true) : Blocks t (j+1) := by
  intro i hi
  by_cases e : i=j
  · simpa [e] using step
  · exact h i (by omega)

theorem extendTrace {n : ℕ} (h : CheckedThrough n) (step : Blocks n (n^2/4/8+1)) :
    CheckedThrough (n+1) := by
  intro t ht
  by_cases e : t=n
  · subst t; exact step
  · exact h t (by omega)

/-- Separate kernel declarations check eight pair sums at a time. Only the
result of each block is retained in the next proof. -/
scoped macro "check_quartic_trace" prev:ident next:ident n:num : command => do
  let t := n.getNat
  let mut commands : Array Lean.Syntax := #[]
  let mut last : Lean.Term ← `(firstBlock $n)
  for j in [:t^2/4/8+1] do
    let name := Lean.mkIdent (Lean.Name.mkSimple s!"trace{t}block{j}")
    let index := Lean.Syntax.mkNumLit (toString j)
    let cmd ← `(set_option maxRecDepth 40000 in
      set_option maxHeartbeats 0 in
      private theorem $name : Blocks $n ($index+1) := nextBlock $last (by decide +kernel))
    commands := commands.push cmd
    last := name
  let finish ← `(private theorem $next : CheckedThrough ($n+1) := extendTrace $prev $last)
  return ⟨Lean.mkNullNode (commands.push finish)⟩

/-- Outside the exceptional field, all quartic polynomials surviving
the trace, norm, invariant partition and square-class tests meet the
first bound of Lemma 9.4. The coordinates a,b,c,d need no isolating
intervals and b,c,d may be given in any order. -/
theorem correction_lt_of_check (cert : CheckedThrough 41) (t s h z : ℕ) (k : ℤ) (trace : t≤40) (norm : h=1 ∨ h=4)
    (zz : z ≤ t^2/4) (sz : z<s) (su : s≤3*t^2/8) (av : s≤(t^2+4*z)/4)
    (bn : 0 ≤ (z:ℤ)^2-4*h)
    (paired : ((t:ℤ)*z-2*k)^2=((t:ℤ)^2-4*s+4*z)*((z:ℤ)^2-4*h))
    (constraints : (Coefficients.mk t s k h).pairConstraints z)
    {a b c d : ℝ} (roots : (Coefficients.mk t s k h).roots a b c d)
    (positive : 0 ≤ a) (small : a ≤ 1) :
    weight b+weight c+weight d < 17/20 := by
  let P : Coefficients := ⟨t,s,k,h⟩
  have c₁ := cert t (by omega) (z/8) (by omega)
  unfold testBlock at c₁
  have c₂ := List.all_eq_true.mp c₁ (z%8) (List.mem_range.mpr (by omega))
  dsimp only at c₂
  rw [show 8*(z/8)+z%8=z by omega,ite_eq_left zz] at c₂
  have c₃ := List.all_eq_true.mp c₂ h (by simpa using norm)
  have skip : ¬ (h=4 ∧ t%2≠0) := by
    intro ⟨eq,odd⟩
    have dv := constraints.2.2.1.resolve_left (by simp [eq])
    have even : (t:ℤ)%2=0 := dv.1
    exact odd (by omega)
  rw [ite_eq_right skip] at c₃
  unfold testZ at c₃
  have sc := le_min su av
  have c₄ := List.all_eq_true.mp c₃ (s-z-1) (List.mem_range.mpr (by omega))
  rw [show z+(s-z-1)+1=s by omega] at c₄
  let q : ℤ := (t:ℤ)*z-2*k
  let A : ℤ := (t:ℤ)^2-4*s+4*z
  let B : ℤ := (z:ℤ)^2-4*h
  have eq : q^2 = A*B := paired
  have an : 0 ≤ A := by
    have av' : 4*s ≤ t^2+4*z := by omega
    have av'' : 4*(s:ℤ) ≤ (t:ℤ)^2+4*z := by exact_mod_cast av'
    dsimp [A]; linarith only [av'']
  have rt : Int.sqrt (A*B) = |q| := by
    rw [← eq,pow_two,Int.sqrt_eq,Int.natCast_natAbs]
  have absq : |q|^2=A*B := by simpa only [sq_abs] using eq
  change (if 0 ≤ A ∧ 0 ≤ B ∧ (Int.sqrt (A*B))^2 = A*B then _ else _) = true at c₄
  rw [ite_eq_left ⟨an,bn,rt ▸ absq⟩, Bool.and_eq_true] at c₄
  change (testK t s h z (((t:ℤ)*z+Int.sqrt (A*B))/2)=true ∧
    testK t s h z (((t:ℤ)*z-Int.sqrt (A*B))/2)=true) at c₄
  have checked : testK t s h z k = true := by
    by_cases pos : 0 ≤ q
    · have kk : ((t:ℤ)*z-Int.sqrt (A*B))/2 = k := by rw [rt,abs_of_nonneg pos]; dsimp [q]; omega
      simpa only [kk] using c₄.2
    · have kk : ((t:ℤ)*z+Int.sqrt (A*B))/2 = k := by rw [rt,abs_of_neg (lt_of_not_ge pos)]; dsimp [q]; omega
      simpa only [kk] using c₄.1
  have rat : estimate P := by simpa [testK,constraints,P] using checked
  have real : (P.total:ℝ)-min (weight (lower P 8 0 1 : ℝ)) (weight 1)<17/20 := by
    unfold estimate at rat
    unfold weight at rat ⊢
    have lifted := (Rat.cast_lt (K := ℝ)).mpr rat
    push_cast [Rat.cast_min] at lifted
    exact lifted
  have low := lower_le P 8 0 1 roots (by simpa using positive)
  have lowpos : 0 ≤ (lower P 8 0 1 : ℝ) := by exact_mod_cast le_lower P 8 0 1 (by decide)
  have bound := min_weight_le lowpos low small
  rw [total_eq P roots] at real
  linarith only [real,bound]

end CatLib.RankFour.QuarticBounds.Outside
