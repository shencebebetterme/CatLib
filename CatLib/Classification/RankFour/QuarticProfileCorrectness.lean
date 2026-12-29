/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticProfileCensus

/-! # Completeness of the quartic arithmetic enumeration

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.QuarticProfiles
open CatLib.RankFour.QuarticDescent CatLib.RankFour.QuarticBounds.Outside Polynomial

private theorem mem_positiveRange {a : ℤ} {n : ℕ} : a∈positiveRange n ↔ 0<a ∧ a≤n := by
  simp [positiveRange]
  constructor
  · rintro ⟨j,inRange,rfl⟩; omega
  · rintro ⟨lo,hi⟩; exact ⟨(a-1).toNat,by omega,by omega⟩

private noncomputable def quad (a b : ℤ) : ℤ[X] := X^2-C a*X+C b

private theorem quad_nonunit (a b : ℤ) : ¬IsUnit (quad a b) := by
  intro hu
  have h := Polynomial.natDegree_eq_zero_of_isUnit hu
  have deg : (quad a b).natDegree=2 := by unfold quad; compute_degree!
  omega

private theorem irreducibilityTest_of_irreducible (P : RatioPolynomial) (h : Irreducible P.polynomial) :
    irreducibilityTest P=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun a _ => decide_eq_true (P.no_integer_root h a)),?_⟩
  apply List.all_eq_true.mpr
  intro b hb
  by_cases div : b ∣ P.h
  · simp only [div,decide_true,Bool.not_true,Bool.false_or]
    apply List.all_eq_true.mpr
    intro a _
    apply decide_eq_true
    by_contra! both
    let c := P.t-a
    let d := P.h/b
    have ta : a+c=P.t := by simp [c]
    have sb : b+d+a*c=P.s := both.1
    have kc : a*d+b*c=P.k := both.2
    have hd : b*d=P.h := by simpa [d,mul_comm] using Int.ediv_mul_cancel div
    have factor : P.polynomial=quad a b*quad c d := by
      simp only [CatLib.RankFour.QuarticBounds.Outside.Coefficients.polynomial,quad,←ta,←sb,←kc,←hd,map_add,map_mul]
      ring
    exact (h.isUnit_or_isUnit factor).elim (quad_nonunit a b) (quad_nonunit c d)
  · simp [div]

private theorem shift_test (P : RatioPolynomial) (x : Fin 4 → ℝ)
    (roots : P.roots (x 0) (x 1) (x 2) (x 3)) (small : x 0<1) :
    P.t<4 ∨ P.s-3*P.t+6<0 ∨ P.k-2*P.s+3*P.t-4<0 ∨ P.h-P.k+P.s-P.t+1<0 := by
  by_contra! all
  obtain ⟨a,b,c,d⟩ := all
  let u := 1-x 0
  have pos : 0<u := sub_pos.mpr small
  have A : 0≤(P.t:ℝ)-4 := by exact_mod_cast (show 0≤P.t-4 by omega)
  have B : 0≤(P.s:ℝ)-3*P.t+6 := by exact_mod_cast b
  have C : 0≤(P.k:ℝ)-2*P.s+3*P.t-4 := by exact_mod_cast c
  have D : 0≤(P.h:ℝ)-P.k+P.s-P.t+1 := by exact_mod_cast d
  have eval : poly P (1-u)=0 := by rw [show 1-u=x 0 by dsimp [u];ring,poly_roots P x roots]; simp
  dsimp only [poly] at eval
  nlinarith only [eval,pow_pos pos 4,mul_nonneg A (pow_nonneg pos.le 3),
    mul_nonneg B (sq_nonneg u),mul_nonneg C pos.le,D]

/-- Four positive, distinct roots with a rational invariant pair enter the
polynomial search once the trace, square norm and d-number tests hold. -/
theorem mem_polynomials (P : RatioPolynomial) (x : Fin 4 → ℝ)
    (roots : P.roots (x 0) (x 1) (x 2) (x 3)) (pos : ∀ i,0<x i)
    (distinct : Function.Injective x) (small : x 0<1) (irr : Irreducible P.polynomial)
    (trace : 5≤P.t ∧ P.t≤13) (u : ℤ) (upos : 0<u) (square : P.h=u^2)
    (ub : 16*u≤P.t^2) (div : P.h∣P.t^4 ∧ P.h^2∣P.s^4 ∧ P.h^3∣P.k^4)
    (z : ℤ) (pair : (z:ℝ)=x 0*x 1+x 2*x 3) : P∈polynomials := by
  obtain ⟨_,zu,zs,sb,az,bz,kp,kb,eq,sz,jz,_⟩ :=
    pair_coordinates P z roots (pos 0) (pos 1) (pos 2) (pos 3) pair
      (distinct.ne (by decide)) (distinct.ne (by decide))
  have zpos : 0<z := by exact_mod_cast (show 0<(z:ℝ) by rw [pair]; positivity [pos 0,pos 1,pos 2,pos 3])
  have pt : pairTest P z=true := decide_eq_true ⟨by omega,bz,eq,sz,jz⟩
  have filter : polynomialTest P=true := by
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true div.2,decide_eq_true (shift_test P x roots small)⟩,
      irreducibilityTest_of_irreducible P irr⟩
  have key : P.k ∈ pairCandidates P.t P.s z P.h := by
    unfold pairCandidates
    dsimp only
    have rt : Int.sqrt ((P.t^2-4*P.s+4*z)*(z^2-4*P.h)) = |P.t*z-2*P.k| := by
      rw [←eq,pow_two,Int.sqrt_eq,Int.natCast_natAbs]
    rw [rt,sq_abs,ite_eq_left eq]
    rcases le_or_gt 0 (P.t*z-2*P.k) with h|h
    · rw [abs_of_nonneg h]
      exact List.mem_cons.mpr (Or.inl (by omega))
    · rw [abs_of_neg h]
      exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by omega)))
  unfold polynomials
  apply List.mem_flatMap.mpr
  refine ⟨P.t,List.mem_filter.mpr ⟨mem_positiveRange.mpr ⟨by omega,by omega⟩,
    decide_eq_true trace.1⟩,?_⟩
  rw [polynomialsAt,List.mem_insertionSort _,List.mem_dedup]
  simp only [List.bind_eq_flatMap,List.mem_flatMap]
  refine ⟨u,List.mem_filter.mpr ⟨mem_positiveRange.mpr ⟨upos,by omega⟩,
    decide_eq_true (square ▸ div.1)⟩,?_⟩
  refine ⟨z,mem_positiveRange.mpr ⟨zpos,by omega⟩,?_⟩
  refine ⟨P.s-z,mem_positiveRange.mpr ⟨by omega,by omega⟩,?_⟩
  rw [show z+(P.s-z)=P.s by omega,←square]
  exact ⟨P.k,key,by simp [kp,kb,pt,filter]⟩

/-- Integrality of the two weighted moments, together with their
normalization, forces the precise moment loops of §3.5. -/
theorem moment_ranges (P : RatioPolynomial) (x q : Fin 4 → ℝ)
    (roots : P.roots (x 0) (x 1) (x 2) (x 3)) (pos : ∀ i,0<x i) (qp : ∀ i,0<q i)
    (small : x 0<1) (mass : ∑ i,q i=1) (first : ∑ i,q i*x i=1)
    (m₂ m₃ : ℤ) (sec : ∑ i,q i*x i^2=(m₂:ℝ)) (third : ∑ i,q i*x i^3=(m₃:ℝ)) :
    2≤m₂ ∧ m₂<P.t ∧ m₂^2≤m₃ ∧ m₃<P.t*m₂ := by
  have bounds (i : Fin 4) : x i<(P.t:ℝ) := by
    rw [roots.1]
    have a := pos 0; have b := pos 1; have c := pos 2; have d := pos 3
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> linarith
  have ss : 0<∑ i,q i*(x i-1)^2 := Finset.sum_pos'
    (fun i _ => mul_nonneg (qp i).le (sq_nonneg _))
    ⟨0,Finset.mem_univ _,mul_pos (qp 0) (sq_pos_of_ne_zero (sub_ne_zero.mpr small.ne))⟩
  have cs := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => q i*x i*(x i-(m₂:ℝ))^2)
    (fun i _ => mul_nonneg (mul_pos (qp i) (pos i)).le (sq_nonneg _))
  have upper (n : ℕ) : ∑ i,q i*x i^(n+1) < (P.t:ℝ)*∑ i,q i*x i^n := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
    intro i _
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
      mul_lt_mul_of_pos_left (bounds i) (mul_pos (qp i) (pow_pos (pos i) n))
  have two := upper 1
  have three := upper 2
  simp only [pow_one,sec,first,third,mul_one] at two three
  have n₁ : 1 < (m₂:ℝ) := by
    simp only [Fin.sum_univ_four] at ss mass sec first
    linarith only [ss,mass,sec,first]
  have n₂ : (m₂:ℝ)^2≤m₃ := by
    simp only [Fin.sum_univ_four] at cs first sec third
    nlinarith only [cs,third,congrArg (fun z : ℝ => z*(m₂:ℝ)) sec,congrArg (fun z : ℝ => z*(m₂:ℝ)^2) first]
  exact ⟨by exact_mod_cast n₁,by exact_mod_cast two,by exact_mod_cast n₂,by exact_mod_cast three⟩

theorem mem_momentPairs (P : RatioPolynomial) (m₂ m₃ : ℤ)
    (range : 2≤m₂ ∧ m₂<P.t ∧ m₂^2≤m₃ ∧ m₃<P.t*m₂)
    (norm : normTest P m₂ m₃=true) : (⟨P,m₂,m₃⟩:Profile)∈momentPairs P := by
  obtain ⟨lo,hi,lo',hi'⟩ := range
  simp only [momentPairs,List.bind_eq_flatMap,List.mem_flatMap]
  refine ⟨m₂,List.mem_filter.mpr ⟨mem_positiveRange.mpr ⟨by omega,by omega⟩,
    decide_eq_true lo⟩,?_⟩
  refine ⟨(m₃-m₂^2).toNat,List.mem_range.mpr (by omega),?_⟩
  rw [show m₂^2+((m₃-m₂^2).toNat:ℤ)=m₃ by omega]
  simp [norm]

/-- The six rows exhaust the actual positive embeddings with least weight
at the least root. In particular every such profile violates Parseval's 5/8 bound. -/
theorem lower_bound_of_profile (P : RatioPolynomial) (x q : Fin 4 → ℝ)
    (r : P.roots (x 0) (x 1) (x 2) (x 3)) (distinct : Function.Injective x)
    (least : ∀ i,x 0≤x i) (qleast : ∀ i,q 0≤q i) (qpos : ∀ i,0<q i)
    (mass : ∑ i,q i=1) (first : ∑ i,q i*x i=1)
    (m₂ m₃ : ℤ) (sec : ∑ i,q i*x i^2=(m₂:ℝ)) (third : ∑ i,q i*x i^3=(m₃:ℝ))
    (hp : P∈polynomials) (hm : (⟨P,m₂,m₃⟩:Profile)∈momentPairs P) :
    (⟨P,m₂,m₃⟩:Profile)∈six ∧ 69/109≤∑ i,(q i)^2 := by
  have compatible := compatible_of_roots P m₂ m₃ x q r least qleast qpos mass first sec third (windows P)
  have member : (⟨P,m₂,m₃⟩:Profile)∈survivingProfiles := by
    exact List.mem_flatMap.mpr ⟨P,hp,List.mem_filter.mpr ⟨hm,compatible⟩⟩
  rw [census_six] at member
  have low := of_decide_eq_true (List.all_eq_true.mp six_traces.2 _ member)
  rw [←traceSq_eq P x q r distinct m₂ m₃ mass first sec third]
  change (69/109:ℚ)≤traceSq P m₂ m₃ at low
  exact ⟨member,by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr low⟩

end CatLib.RankFour.QuarticProfiles
