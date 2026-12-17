/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.NormTest
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Monic divisors detected by the degree and constant-term search -/

@[expose] public section
noncomputable section

namespace Papers.Rank4

open Polynomial
open scoped Polynomial

private def quad (u c : ℤ) : ℤ[X] := X^2-C u*X+C c

private def cubic (a b c : ℤ) : ℤ[X] := X^3+C a*X^2+C b*X+C c

theorem Coefficients.monic (q : Coefficients) : q.polynomial.Monic := by
  unfold Coefficients.polynomial
  monicity <;> norm_num

theorem Coefficients.natDegree (q : Coefficients) : q.polynomial.natDegree = 4 := by
  unfold Coefficients.polynomial
  compute_degree <;> norm_num

@[simp] theorem Coefficients.coeff_zero (q : Coefficients) : q.polynomial.coeff 0 = q.constant := by
  simp [Coefficients.polynomial]

private theorem linear_split (q : Coefficients) (u : ℤ) (root : q.evalInt u = 0) :
    q.polynomial = (X-C u)*cubic (q.cubic+u) (q.quadratic+(q.cubic+u)*u)
      (q.linear+(q.quadratic+(q.cubic+u)*u)*u) := by
  have val : q.constant = -u*(q.linear+(q.quadratic+(q.cubic+u)*u)*u) := by
    unfold Coefficients.evalInt at root
    linarith only [root]
  unfold Coefficients.polynomial cubic
  rw [val]
  simp only [map_add,map_neg,map_mul]
  ring

private theorem quadratic_split (q : Coefficients) (u c : ℤ)
    (constant : c*((q.quadratic-u*(-q.cubic-u))-c) = q.constant)
    (linear : u*((q.quadratic-u*(-q.cubic-u))-c)+(-q.cubic-u)*c = -q.linear) :
    q.polynomial = quad u c * quad (-q.cubic-u) (q.quadratic-u*(-q.cubic-u)-c) := by
  have val : q.linear = -(u*((q.quadratic-u*(-q.cubic-u))-c)+(-q.cubic-u)*c) := by omega
  unfold Coefficients.polynomial quad
  rw [← constant,val]
  simp only [map_neg,map_sub,map_add,map_mul]
  ring

private theorem quad_monic (u c : ℤ) : (quad u c).Monic := by unfold quad; monicity <;> norm_num
private theorem quad_degree (u c : ℤ) : (quad u c).natDegree = 2 := by unfold quad; compute_degree <;> norm_num
private theorem cubic_monic (a b c : ℤ) : (cubic a b c).Monic := by unfold cubic; monicity <;> norm_num
private theorem cubic_degree (a b c : ℤ) : (cubic a b c).natDegree = 3 := by unfold cubic; compute_degree <;> norm_num

/-- Each key produced by the executable test represents a genuine monic
polynomial divisor of the corresponding degree and absolute constant term. -/
theorem divisorKeys_sound {q : Coefficients} {key : NormKey} (hk : key ∈ divisorKeys q) :
    ∃ f : ℤ[X], f.Monic ∧ f ∣ q.polynomial ∧ f.natDegree = key.1 ∧ (f.coeff 0).natAbs = key.2 := by
  simp only [divisorKeys,List.mem_cons,List.mem_flatMap,List.mem_append,List.mem_map,List.mem_filter,
    decide_eq_true_eq] at hk
  rcases hk with rfl|⟨u,_,hk|⟨c,⟨hc,hl⟩,rfl⟩⟩
  · exact ⟨_,q.monic,dvd_refl _,q.natDegree,by simp⟩
  · split_ifs at hk with h
    · have fact := linear_split q u h.2
      let a := q.cubic+u
      let b := q.quadratic+a*u
      let c := q.linear+b*u
      have prod : q.constant = -c*u := by
        have root := h.2
        dsimp [Coefficients.evalInt] at root
        dsimp [a,b,c]
        linarith only [root]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl
      · exact ⟨_,monic_X_sub_C u,⟨_,fact⟩,natDegree_X_sub_C _,by simp⟩
      · refine ⟨cubic a b c,cubic_monic ..,⟨X-C u,fact.trans (mul_comm _ _)⟩,cubic_degree ..,?_⟩
        rw [prod,Int.mul_ediv_cancel _ h.1.ne']
        simp [cubic]
    · simp at hk
  · have eq := quadratic_split q u c (mem_quadraticEntries.mp hc) hl
    exact ⟨_,quad_monic u c,⟨_,eq⟩,quad_degree ..,by simp [quad]⟩

theorem traceDomain_contains (q : Coefficients) (u : ℤ) (lo : 0 ≤ u) (hi : u ≤ -q.cubic) :
    u ∈ traceDomain q := List.mem_map.mpr ⟨u.toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg lo⟩

theorem nextCoeff_quartic (q : Coefficients) : q.polynomial.nextCoeff = q.cubic := by
  rw [nextCoeff_of_natDegree_pos (q.natDegree ▸ (by decide : 0 < 4)),q.natDegree]
  have cc (z : ℤ) (k : ℕ) (hk : k ≠ 0) : ((z : ℤ[X]).coeff k) = 0 := by
    rw [← map_intCast (C : ℤ →+* ℤ[X]) z,coeff_C]
    simp [hk]
  simp [Coefficients.polynomial,coeff_X_pow,cc]

private theorem trace_nonnegative {f : ℤ[X]} (hf : f.Monic)
    (pos : ∀ z : ℂ, aeval z f = 0 → 0 < z.re) : 0 ≤ -f.nextCoeff := by
  let F := f.map (algebraMap ℤ ℂ)
  have h := (IsAlgClosed.splits F).nextCoeff_eq_neg_sum_roots_of_monic (hf.map _)
  have n : F.nextCoeff = (f.nextCoeff : ℂ) := nextCoeff_map (Int.cast_injective (α := ℂ)) _
  have nonneg (s : Multiset ℂ) (hs : ∀ z ∈ s, 0 ≤ z.re) : 0 ≤ s.sum.re := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.sum_cons,Complex.add_re]
      exact add_nonneg (hs z (Multiset.mem_cons_self ..)) (ih fun y hy => hs y (Multiset.mem_cons_of_mem hy))
  have real := congrArg Complex.re (n.symm.trans h)
  simp only [Complex.intCast_re,Complex.neg_re] at real
  have p := nonneg F.roots (fun z hz => (pos z (by
    simpa [aeval_def,eval₂_eq_eval_map] using (mem_roots (hf.map (algebraMap ℤ ℂ)).ne_zero).mp hz)).le)
  exact_mod_cast (show 0 ≤ -(f.nextCoeff : ℝ) by linarith)

/-- The positive trace of each nonconstant monic divisor lies in the
searched trace interval; in top degree its trace is the entire trace. -/
theorem divisor_trace_bounds {q : Coefficients} {g : ℤ[X]} (hg : g.Monic)
    (deg : 0 < g.natDegree) (div : g ∣ q.polynomial)
    (pos : ∀ z : ℂ, aeval z q.polynomial = 0 → 0 < z.re) :
    0 < -g.nextCoeff ∧ -g.nextCoeff ≤ -q.cubic ∧ (g.natDegree = 4 → g.nextCoeff = q.cubic) := by
  obtain ⟨h,fact⟩ := div
  have hh := hg.of_mul_monic_left (fact ▸ q.monic)
  have nonneg := trace_nonnegative hh (fun z hz => pos z (by rw [fact,map_mul,hz,mul_zero]))
  have sum := hg.nextCoeff_mul hh
  rw [← fact,nextCoeff_quartic] at sum
  refine ⟨?_,by omega,?_⟩
  · let G := g.map (algebraMap ℤ ℂ)
    have tr := (IsAlgClosed.splits G).nextCoeff_eq_neg_sum_roots_of_monic (hg.map _)
    have k : G.nextCoeff = (g.nextCoeff : ℂ) := nextCoeff_map (Int.cast_injective (α := ℂ)) _
    have total (s : Multiset ℂ) (hp : ∀ x ∈ s, 0 < x.re) :
        0 ≤ s.sum.re ∧ (s ≠ 0 → 0 < s.sum.re) := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih =>
        have h₁ := hp x (Multiset.mem_cons_self ..)
        have h₂ := (ih (fun z hz => hp z (Multiset.mem_cons_of_mem hz))).1
        rw [Multiset.sum_cons,Complex.add_re]
        exact ⟨(add_pos_of_pos_of_nonneg h₁ h₂).le,fun _ => add_pos_of_pos_of_nonneg h₁ h₂⟩
    have card : G.roots.card = g.natDegree := (IsAlgClosed.splits G).natDegree_eq_card_roots.symm.trans
      (natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _)
    have hpos := (total G.roots (fun z hz => pos z (by
      have van : aeval z g = 0 := by
        simpa [aeval_def,eval₂_eq_eval_map] using (mem_roots (hg.map (algebraMap ℤ ℂ)).ne_zero).mp hz
      rw [fact,map_mul,van,zero_mul]))).2 (by intro h; simp [h] at card; omega)
    have real := congrArg Complex.re (k.symm.trans tr)
    simp only [Complex.intCast_re,Complex.neg_re] at real
    exact_mod_cast (show 0 < -(g.nextCoeff : ℝ) by linarith)
  · intro df
    have d := natDegree_mul hg.ne_zero hh.ne_zero
    rw [← fact,q.natDegree,df] at d
    have h1 := hh.natDegree_eq_zero.mp (show h.natDegree = 0 by omega)
    rw [h1,mul_one] at fact
    rw [← fact,nextCoeff_quartic]

private theorem mem_both_linear {q : Coefficients} {u : ℤ} (pos : 0 < u)
    (dom : u ∈ traceDomain q) (root : q.evalInt u = 0) :
    (1,u.natAbs) ∈ divisorKeys q ∧ (3,(q.constant/u).natAbs) ∈ divisorKeys q := by
  constructor <;> apply List.mem_cons_of_mem <;>
    exact List.mem_flatMap.mpr ⟨u,dom,List.mem_append_left _ (by simp [pos,root])⟩

private theorem linear_keys {q : Coefficients} {f g : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = 1)
    (hg : g.Monic) (fact : q.polynomial = f*g)
    (roots : ∀ z : ℂ, aeval z q.polynomial = 0 → 0 < z.re) :
    (1,(f.coeff 0).natAbs) ∈ divisorKeys q ∧ (3,(g.coeff 0).natAbs) ∈ divisorKeys q := by
  let u := -f.coeff 0
  have fh : f = X-C u := by simpa [u] using hf.eq_X_add_C hd
  have rt : q.polynomial.eval u = 0 := by rw [fact,fh]; simp
  have rp := roots (u : ℂ) (by rw [fact,fh]; simp)
  have pos : 0 < u := by exact_mod_cast rp
  have tr := trace_nonnegative hg (fun z hz => roots z (by rw [fact,map_mul,hz,mul_zero]))
  have next := hf.nextCoeff_mul hg
  rw [← fact,nextCoeff_quartic,nextCoeff_of_natDegree_pos (hd ▸ (by decide : 0 < 1)),hd] at next
  have hi : u ≤ -q.cubic := by dsimp [u]; simp at next; omega
  have root : q.evalInt u = 0 := by
    simp [Coefficients.polynomial] at rt
    unfold Coefficients.evalInt
    linarith only [rt]
  obtain ⟨key₁,key₃⟩ := mem_both_linear pos (traceDomain_contains q u pos.le hi) root
  have c := congrArg (fun x : ℤ[X] => x.coeff 0) fact
  simp only [Coefficients.coeff_zero, Polynomial.mul_coeff_zero] at c
  have eq : q.constant = -g.coeff 0 * u := by rw [c]; dsimp [u]; ring
  rw [eq,Int.mul_ediv_cancel _ pos.ne'] at key₃
  exact ⟨by simpa [u] using key₁,by simpa using key₃⟩

private theorem monic_quadratic {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = 2) :
    f = quad (-f.coeff 1) (f.coeff 0) := by
  have rep := f.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have lead : f.coeff 2 = 1 := hd ▸ hf.coeff_natDegree
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ] at rep
  convert rep using 1
  simp [quad,lead]
  ring

private theorem quadratic_key {q : Coefficients} {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (df : f.natDegree = 2) (dg : g.natDegree = 2) (fact : q.polynomial = f*g)
    (roots : ∀ z : ℂ, aeval z q.polynomial = 0 → 0 < z.re) :
    (2,(f.coeff 0).natAbs) ∈ divisorKeys q := by
  let u := -f.coeff 1
  let v := -g.coeff 1
  let c := f.coeff 0
  let d := g.coeff 0
  have evals (x : ℤ) :
      x^4+q.cubic*x^3+q.quadratic*x^2+q.linear*x+q.constant =
        (x^2-u*x+c)*(x^2-v*x+d) := by
    have eq := congrArg (eval x) (fact.trans (congrArg₂ (·*·) (monic_quadratic hf df) (monic_quadratic hg dg)))
    simpa [Coefficients.polynomial,quad,u,v,c,d] using eq
  have h₀ := evals 0
  have h₁ := evals 1
  have h₂ := evals 2
  have h₃ := evals (-1)
  have trace : u+v = -q.cubic := by linarith only [h₀,h₁,h₂,h₃]
  have pair : u*v+c+d = q.quadratic := by linarith only [h₀,h₁,h₂,h₃]
  have lin : u*d+v*c = -q.linear := by linarith only [h₀,h₁,h₂,h₃]
  have mul : c*d = q.constant := by simpa using h₀.symm
  have nonneg {r : ℤ[X]} (hr : r.Monic) (deg : r.natDegree = 2) (div : r ∣ q.polynomial) :
      0 ≤ -r.coeff 1 := by
    obtain ⟨s,hs⟩ := div
    have h := trace_nonnegative hr (fun z hz => roots z (by rw [hs,map_mul,hz,zero_mul]))
    simpa only [nextCoeff_of_natDegree_pos (deg ▸ (by decide : 0 < 2)),deg] using h
  have lo := nonneg hf df ⟨g,fact⟩
  have hi := nonneg hg dg ⟨f,fact.trans (mul_comm _ _)⟩
  have vval : -q.cubic-u = v := by omega
  have dval : q.quadratic-u*v-c = d := by linarith only [pair]
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨u,traceDomain_contains q u lo (by change 0 ≤ v at hi; omega),List.mem_append_right _ ?_⟩
  apply List.mem_map.mpr
  refine ⟨c,List.mem_filter.mpr ⟨mem_quadraticEntries.mpr ?_,decide_eq_true ?_⟩,rfl⟩ <;>
    rw [vval,dval] <;> assumption

/-- Conversely all positive-degree monic divisors occur when the quartic
has positive real roots, the setting of both categorical Casimirs. -/
theorem divisorKeys_complete {q : Coefficients} {f : ℤ[X]} (hf : f.Monic)
    (pos : 0 < f.natDegree) (div : f ∣ q.polynomial)
    (roots : ∀ z : ℂ, aeval z q.polynomial = 0 → 0 < z.re) :
    (f.natDegree,(f.coeff 0).natAbs) ∈ divisorKeys q := by
  obtain ⟨g,fact⟩ := div
  have hg := hf.of_mul_monic_left (fact ▸ q.monic)
  have deg := natDegree_mul hf.ne_zero hg.ne_zero
  rw [← fact,q.natDegree] at deg
  have cases : f.natDegree=1 ∨ f.natDegree=2 ∨ f.natDegree=3 ∨ f.natDegree=4 := by omega
  rcases cases with hd|hd|hd|hd
  · rw [hd]
    exact (linear_keys hf hd hg fact roots).1
  · rw [hd]
    exact quadratic_key hf hg hd (by omega) fact roots
  · rw [hd]
    exact (linear_keys hg (by omega) hf (fact.trans (mul_comm _ _)) roots).2
  · have eq : g = 1 := hg.natDegree_eq_zero.mp (by omega)
    rw [eq,mul_one] at fact
    rw [← fact,q.natDegree,q.coeff_zero]
    exact List.mem_cons_self

end Papers.Rank4
