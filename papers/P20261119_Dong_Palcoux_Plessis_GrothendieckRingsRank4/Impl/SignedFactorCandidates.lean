/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.DNumberTest

/-! # Exact monic factors of positive-rooted signed Casimir quartics -/
@[expose] public section
namespace Papers.Rank4
open Polynomial

/-- Synthetic division of a monic quartic by the linear factor at `u`. -/
def cubicComplement (q : Coefficients) (u : ℤ) : Factor :=
  let a := q.cubic+u
  let b := q.quadratic+a*u
  .cub a b (q.linear+b*u)

/-- Search all nonconstant monic factors, including reducible ones. -/
def signedFactorCandidates (q : Coefficients) : List Factor :=
  .quart q :: (traceDomain q).flatMap fun u =>
    (if q.evalInt u = 0 then [.lin (-u),cubicComplement q u] else []) ++
    (quadraticSplits q u).map fun pair => .quad pair.1.1 pair.1.2

private theorem linear_product {q : Coefficients} {u : ℤ} (h : q.evalInt u=0) :
    q.polynomial = (Factor.lin (-u)).polynomial*(cubicComplement q u).polynomial := by
  have val : q.constant = -u*(q.linear+(q.quadratic+(q.cubic+u)*u)*u) := by
    unfold Coefficients.evalInt at h
    linarith only [h]
  simp only [Coefficients.polynomial,cubicComplement,Factor.polynomial,val,map_neg,map_mul,map_add]
  ring

private theorem quadratic_product {q : Coefficients} {u c : ℤ}
    (prod : c*((q.quadratic-u*(-q.cubic-u))-c)=q.constant)
    (lin : u*((q.quadratic-u*(-q.cubic-u))-c)+(-q.cubic-u)*c= -q.linear) :
    q.polynomial = (Factor.quad (-u) c).polynomial *
      (Factor.quad (-(-q.cubic-u)) (q.quadratic-u*(-q.cubic-u)-c)).polynomial := by
  have val : q.linear = -(u*((q.quadratic-u*(-q.cubic-u))-c)+(-q.cubic-u)*c) := by omega
  simp only [Coefficients.polynomial,Factor.polynomial,←prod,val,map_neg,map_add,map_sub,map_mul]
  ring

/-- The enumeration only produces divisors, without assumptions on the roots. -/
theorem signedFactorCandidates_sound {q : Coefficients} {F : Factor}
    (mem : F ∈ signedFactorCandidates q) : F.polynomial ∣ q.polynomial := by
  rw [signedFactorCandidates,List.mem_cons] at mem
  rcases mem with rfl|inner
  · exact dvd_refl _
  obtain ⟨u,_,inner⟩ := List.mem_flatMap.mp inner
  rcases List.mem_append.mp inner with lin|quad
  · split at lin
    next root =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at lin
      rcases lin with rfl|rfl
      · exact ⟨_,linear_product root⟩
      · exact ⟨_,(linear_product root).trans (mul_comm _ _)⟩
    next => simp at lin
  · obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp quad
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    obtain ⟨prod,lin⟩ := List.mem_filter.mp hc
    exact ⟨_,quadratic_product (mem_quadraticEntries.mp prod) (of_decide_eq_true lin)⟩

private theorem linear_mem {q : Coefficients} {f g : ℤ[X]}
    (mon : f.Monic) (deg : f.natDegree=1) (fact : q.polynomial=f*g)
    (roots : ∀ z : ℂ,aeval z q.polynomial=0 → 0<z.re) :
    (∃ F ∈ signedFactorCandidates q,F.polynomial=f) ∧
    (∃ G ∈ signedFactorCandidates q,G.polynomial=g) := by
  let u := -f.coeff 0
  have eq : (Factor.lin (-u)).polynomial=f := by simpa [Factor.polynomial,u] using (mon.eq_X_add_C deg).symm
  have bounds := divisor_trace_bounds mon (by omega) ⟨g,fact⟩ roots
  have tr : -f.nextCoeff=u := by rw [nextCoeff_of_natDegree_pos (by omega),deg]
  rw [tr] at bounds
  have val : q.polynomial.eval u=0 := by rw [fact,←eq]; simp [Factor.polynomial]
  have root : q.evalInt u=0 := by
    simp [Coefficients.polynomial] at val
    unfold Coefficients.evalInt
    linarith only [val]
  have both : ∀ F ∈ [Factor.lin (-u),cubicComplement q u],F ∈ signedFactorCandidates q := by
    intro F hF
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨u,traceDomain_contains q u bounds.1.le bounds.2.1,List.mem_append_left _ (by simpa [root] using hF)⟩
  refine ⟨⟨.lin (-u),both _ (by simp),eq⟩,⟨cubicComplement q u,both _ (by simp),?_⟩⟩
  apply mul_left_cancel₀ mon.ne_zero
  rw [←fact,linear_product root,eq]

private theorem quad_repr {f : ℤ[X]} (mon : f.Monic) (deg : f.natDegree=2) :
    f=(Factor.quad (f.coeff 1) (f.coeff 0)).polynomial := by
  have rep := f.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  have lead : f.coeff 2=1 := deg ▸ mon.coeff_natDegree
  conv_lhs => rw [rep]
  simp [Factor.polynomial,Finset.sum_range_succ,lead]
  ring

private theorem quad_mem {q : Coefficients} {f g : ℤ[X]}
    (mon : f.Monic) (deg : f.natDegree=2) (mg : g.Monic) (dg : g.natDegree=2)
    (fact : q.polynomial=f*g) (roots : ∀ z : ℂ,aeval z q.polynomial=0 → 0<z.re) :
    ∃ F ∈ signedFactorCandidates q,F.polynomial=f := by
  let u := -f.coeff 1
  let v := -g.coeff 1
  let c := f.coeff 0
  let d := g.coeff 0
  have vals (x : ℤ) :
      x^4+q.cubic*x^3+q.quadratic*x^2+q.linear*x+q.constant =
      (x^2-u*x+c)*(x^2-v*x+d) := by
    have eq := congrArg (eval x) (fact.trans (congrArg₂ (·*·) (quad_repr mon deg) (quad_repr mg dg)))
    simpa [Factor.polynomial,Coefficients.polynomial,u,v,c,d,sub_eq_add_neg] using eq
  have h₀ := vals 0
  have h₁ := vals 1
  have h₂ := vals (-1)
  have h₃ := vals 2
  have tr : q.cubic = -(u+v) := by linarith only [h₀,h₁,h₂,h₃]
  have middle : q.quadratic = u*v+c+d := by linarith only [h₀,h₁,h₂,h₃]
  have lin : q.linear = -(u*d+v*c) := by linarith only [h₀,h₁,h₂,h₃]
  have prod : q.constant=c*d := by simpa using h₀
  have bounds := divisor_trace_bounds mon (by omega) ⟨g,fact⟩ roots
  have trace : -f.nextCoeff=u := by rw [nextCoeff_of_natDegree_pos (by omega),deg]
  rw [trace] at bounds
  have sum : q.quadratic-u*(-q.cubic-u) = c+d := by rw [middle,tr];ring
  have vval : -q.cubic-u=v := by omega
  refine ⟨.quad (-u) c,?_,by simpa [u,c] using (quad_repr mon deg).symm⟩
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨u,traceDomain_contains q u bounds.1.le bounds.2.1,List.mem_append_right _ ?_⟩
  apply List.mem_map.mpr
  refine ⟨((-u,c),(-v,d)),?_,rfl⟩
  dsimp only [quadraticSplits]
  rw [sum,vval]
  apply List.mem_map.mpr
  exact ⟨c,List.mem_filter.mpr ⟨mem_quadraticEntries.mpr (by simp [prod]),
    by simp [lin]⟩,by simp⟩

/-- Every monic nonconstant divisor of a quartic with positive real roots
is represented, including the complementary cubic of each linear divisor. -/
theorem signedFactorCandidates_complete {q : Coefficients} {f : ℤ[X]} (mon : f.Monic)
    (pos : 0<f.natDegree) (div : f ∣ q.polynomial)
    (roots : ∀ z : ℂ,aeval z q.polynomial=0 → 0<z.re) :
    ∃ F ∈ signedFactorCandidates q,F.polynomial=f := by
  obtain ⟨g,fact⟩ := div
  have mg := mon.of_mul_monic_left (fact ▸ q.monic)
  have sum := natDegree_mul mon.ne_zero mg.ne_zero
  rw [←fact,q.natDegree] at sum
  have cases : f.natDegree=1 ∨ f.natDegree=2 ∨ f.natDegree=3 ∨ f.natDegree=4 := by omega
  rcases cases with deg|deg|deg|deg
  · exact (linear_mem mon deg fact roots).1
  · exact quad_mem mon deg mg (by omega) fact roots
  · exact (linear_mem mg (by omega) (fact.trans (mul_comm _ _)) roots).2
  · have one := mg.natDegree_eq_zero.mp (show g.natDegree=0 by omega)
    exact ⟨.quart q,List.mem_cons_self,by simpa [Factor.polynomial,one] using fact⟩

/-- Filter by all the coefficient divisibilities of Ostrik's criterion. -/
def signedDNumberCandidates (q : Coefficients) : List Factor :=
  (signedFactorCandidates q).filter Factor.dNumber

end Papers.Rank4
