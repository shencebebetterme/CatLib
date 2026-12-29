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

/-- Constant terms of the first quadratic factor with traces `u` and `v`,
sum of constant terms `b`, linear coefficient `l`, and product `p`.
For unequal traces the linear equation determines the candidate. -/
def quadraticConstants (u v b l p : ℤ) : List ℤ :=
  if v = u then
    if u*b = -l then quadraticEntries b p else []
  else
    let n := -l-u*b
    let c := n/(v-u)
    if (v-u)*c = n ∧ c*(b-c) = p then [c] else []

theorem mem_quadraticConstants {u v b l p c : ℤ} :
    c ∈ quadraticConstants u v b l p ↔ c*(b-c) = p ∧ u*(b-c) + v*c = -l := by
  unfold quadraticConstants
  split
  · subst v
    rw [show u*(b-c) + u*c = u*b by ring]
    split <;> simp_all only [mem_quadraticEntries,List.not_mem_nil,and_true,and_false]
  · rename_i ne
    have nz : v-u ≠ 0 := sub_ne_zero.mpr ne
    dsimp only
    constructor
    · intro h
      split at h
      next ok =>
        obtain rfl := List.mem_singleton.mp h
        refine ⟨ok.2,?_⟩
        linear_combination ok.1
      next => simp at h
    · rintro ⟨prod,lin⟩
      have eqn : (v-u)*c = -l-u*b := by linear_combination lin
      rw [←eqn,Int.mul_ediv_cancel_left _ nz,ite_eq_left ⟨rfl,prod⟩]
      exact List.mem_singleton_self _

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
    let quadratics := quadraticConstants u v b q.linear q.constant
    linear ++ quadratics.map (fun c => (2,c.natAbs))
  (4,q.constant.natAbs) :: smaller

/-- All norm inequalities imposed by the indicated distinguished signed factor. -/
def dominatesNorms (e : NormKey) (required : List NormKey) : Bool :=
  required.all fun f => decide (f.2^e.1 ∣ e.2^f.1)

/-- Each norm key has positive degree and divides the quartic constant. -/
theorem normKey_data {q : Coefficients} {e : NormKey} (he : e ∈ divisorKeys q) :
    0 < e.1 ∧ e.2 ∣ q.constant.natAbs := by
  simp only [divisorKeys,List.mem_cons,List.mem_flatMap,List.mem_append,List.mem_map,
    mem_quadraticConstants] at he
  rcases he with rfl|⟨u,_,h|⟨c,⟨hc,_⟩,rfl⟩⟩
  · exact ⟨Nat.succ_pos _,dvd_refl _⟩
  · split at h
    next root =>
      have val := root.2
      unfold Coefficients.evalInt at val
      have eq : q.constant = -(((u+q.cubic)*u+q.quadratic)*u+q.linear)*u := by
        linarith only [val]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · refine ⟨Nat.succ_pos _,?_⟩
        rw [eq,Int.natAbs_mul]
        exact dvd_mul_left _ _
      · refine ⟨Nat.succ_pos _,?_⟩
        dsimp only
        rw [eq,Int.mul_ediv_cancel _ root.1.ne',Int.natAbs_mul]
        exact dvd_mul_right _ _
    next => simp at h
  · refine ⟨Nat.succ_pos _,?_⟩
    rw [←hc,Int.natAbs_mul]
    exact dvd_mul_right _ _

/-- A necessary constant-term test avoids factoring either polynomial when
the ordinary norm cannot divide the fourth power of the signed norm. -/
def normTestWith (r s : Coefficients) (accept : NormKey → Bool) : Bool :=
  decide (r.constant.natAbs ∣ s.constant.natAbs ^ 4) &&
    let F := divisorKeys r
    let G := divisorKeys s
    G.any fun e => dominatesNorms e (F ++ G) && accept e

theorem normTestWith_iff (r s : Coefficients) (accept : NormKey → Bool) :
    normTestWith r s accept = true ↔
      ∃ e ∈ divisorKeys s, (∀ f ∈ divisorKeys r ++ divisorKeys s,
        f.2 ^ e.1 ∣ e.2 ^ f.1) ∧ accept e = true := by
  simp only [normTestWith,dominatesNorms,Bool.and_eq_true,List.any_eq_true,
    List.all_eq_true,decide_eq_true_eq]
  refine and_iff_right_of_imp ?_
  rintro ⟨e,he,h,_⟩
  obtain ⟨pos,dvd⟩ := normKey_data he
  have hr : r.constant.natAbs ^ e.1 ∣ e.2 ^ 4 :=
    h (4,r.constant.natAbs) (List.mem_append_left _ (List.mem_cons_self ..))
  exact (dvd_pow_self _ pos.ne').trans (hr.trans (pow_dvd_pow_of_dvd dvd _))

/-- Existence of a possible signed global codegree at the level of absolute norms. -/
def jointNormTest (ordinary signed : Coefficients) : Bool :=
  normTestWith ordinary signed (fun _ => true)

theorem jointNormTest_iff (ordinary signed : Coefficients) :
    jointNormTest ordinary signed = true ↔
      ∃ e ∈ divisorKeys signed, ∀ f ∈ divisorKeys ordinary ++ divisorKeys signed,
        f.2 ^ e.1 ∣ e.2 ^ f.1 := by
  simp only [jointNormTest,normTestWith_iff,and_true]

end Papers.Rank4
