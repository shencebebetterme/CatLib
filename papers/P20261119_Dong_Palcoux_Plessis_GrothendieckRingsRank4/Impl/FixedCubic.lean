/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:40:23 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCensusArithmetic

/-! # The cubic factor of the fixed-involution Casimir

After removing the factor `X - 2`, the remaining cubic has the form
`X³ - S X² + B X - 2 B`. If it splits completely, its positive integral
roots have reciprocal sum `1/2`, so each is at most 42. Otherwise a
linear factor complementary to a quadratic d-number has root dividing
both `2 S` and `2 B`. These two bounds avoid factoring quartics of large
trace during the historical check.
-/

@[expose] public section
namespace Papers.Rank4.FixedCubic

def quartic (S B : ℤ) : Coefficients := ⟨-(S+2),B+2*S,-(4*B),4*B⟩

private theorem complement {S B : ℤ} (s : 2 < S) :
    Factor.cub (-S) B (-(2*B)) ∈ signedFactorCandidates (quartic S B) := by
  have root : (quartic S B).evalInt 2 = 0 := by
    simp only [quartic,CatLib.RankFour.Census.Coefficients.evalInt]
    ring
  have comp : cubicComplement (quartic S B) 2 = Factor.cub (-S) B (-(2*B)) := by
    simp [quartic,cubicComplement]
    ring_nf
    simp
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨2,?_,?_⟩)
  · exact List.mem_map.mpr ⟨2,List.mem_range.mpr (by simp only [quartic]; omega),rfl⟩
  · simp [root,comp]

private theorem split_or {q : Coefficients} {f : Factor}
    (passes : ordinaryCodegreeSieve q = true) (mem : f ∈ signedFactorCandidates q) :
    f.dNumber = true ∨ ∃ g h, g ∈ signedFactorCandidates q ∧ h ∈ signedFactorCandidates q ∧
      g.degree ≤ h.degree ∧ g.degree + h.degree = f.degree ∧
      ∀ x ∈ [0,1,2,3], f.evalInt x = g.evalInt x * h.evalInt x := by
  have key := List.all_eq_true.mp passes f mem
  simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at key
  rcases key with ok | ⟨g,mg,h,mh,deg,prod⟩
  · exact Or.inl ok
  right
  rcases le_total g.degree h.degree with le|le
  · exact ⟨g,h,mg,mh,le,deg,prod⟩
  · exact ⟨h,g,mh,mg,le,(add_comm ..).trans deg,fun x hx => (prod _ hx).trans (mul_comm ..)⟩

private theorem linear_quad {q : Coefficients} {S B : ℤ}
    (passes : ordinaryCodegreeSieve q = true)
    (mem : Factor.cub (-S) B (-(2*B)) ∈ signedFactorCandidates q)
    (dn : (Factor.cub (-S) B (-(2*B))).dNumber ≠ true) :
    ∃ d t c : ℤ, Factor.quad (-t) c ∈ signedFactorCandidates q ∧
      S = d + t ∧ B = c + d * t ∧ 2*B = d*c := by
  obtain ⟨g,h,mg,mh,le,deg,prod⟩ := (split_or passes mem).resolve_left dn
  cases g <;> cases h <;> simp [Factor.degree] at deg le
  rename_i a b c
  have zero := prod 0 (by decide)
  have one := prod 1 (by decide)
  have two := prod 2 (by decide)
  simp only [Factor.evalInt] at zero one two
  refine ⟨-a,-b,c,by simpa only [neg_neg] using mh,?_,?_,?_⟩ <;>
    nlinarith only [zero,one,two]

private theorem quad_split {q : Coefficients} {t c : ℤ}
    (passes : ordinaryCodegreeSieve q = true)
    (mem : Factor.quad (-t) c ∈ signedFactorCandidates q)
    (dn : ¬ c ∣ t^2) : ∃ e f : ℤ, t = e + f ∧ c = e * f := by
  have bad : (Factor.quad (-t) c).dNumber ≠ true := by simp [Factor.dNumber,dn]
  obtain ⟨g,h,mg,mh,le,deg,prod⟩ := (split_or passes mem).resolve_left bad
  cases g <;> cases h <;> simp [Factor.degree] at deg le
  rename_i a b
  have zero := prod 0 (by decide)
  have one := prod 1 (by decide)
  simp only [Factor.evalInt] at zero one
  refine ⟨-a,-b,?_,?_⟩ <;> nlinarith only [zero,one]

private theorem root_bound {S B d : ℤ} (s : 2 < S) (b : 0 < B)
    (root : d^2*(S-d) = B*(d-2)) : 3 ≤ d := by
  by_contra! h
  have hz : 0 ≤ B*(d-2) := root ▸ mul_nonneg (sq_nonneg d) (by omega)
  have ed : d = 2 := by
    have := nonneg_of_mul_nonneg_right hz b
    omega
  subst d
  linarith only [s,root]

private theorem egyptian_bound {d e f : ℤ} (ed : 3 ≤ e) (fd : 3 ≤ f) (hd : 3 ≤ d)
    (eq : d * e * f = 2 * (d * e + d * f + e * f)) : d ≤ 42 := by
  have prod : 0 < e*f := mul_pos (by omega) (by omega)
  have pos : 0 < e*f - 2*(e+f) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ d by omega)
    nlinarith only [eq,prod]
  apply le_of_mul_le_mul_right _ pos
  have le := mul_nonneg (show 0 ≤ e-3 by omega) (show 0 ≤ f-3 by omega)
  have one : 1 ≤ e*f - 2*(e+f) := by omega
  nlinarith only [eq,le,one]

private theorem split_bound {S B d e f : ℤ} (s : 2 < S) (b : 0 < B)
    (hs : S = d + (e + f)) (hb : B = e*f + d*(e+f)) (hc : 2*B = d*(e*f)) :
    S ≤ 126 := by
  have key : d * e * f = 2 * (d*e + d*f + e*f) := by nlinarith only [hb,hc]
  have ud : 3 ≤ d := by
    apply root_bound s b
    rw [hs]
    nlinarith only [congrArg (d * ·) hb,hc]
  have ue : 3 ≤ e := by
    apply root_bound s b
    rw [hs]
    nlinarith only [congrArg (e * ·) hb,hc]
  have uf : 3 ≤ f := by
    apply root_bound s b
    rw [hs]
    nlinarith only [congrArg (f * ·) hb,hc]
  have := egyptian_bound ue uf ud key
  have := egyptian_bound uf ud ue (by nlinarith only [key])
  have := egyptian_bound ud ue uf (by nlinarith only [key])
  omega

def rootTest (S B : ℤ) (d : ℕ) : Bool :=
  let u := (d:ℤ)
  decide (3 ≤ u ∧ u^2*(S-u) = B*(u-2) ∧ (2*B)/u ∣ (S-u)^2)

def quadraticTest (S B : ℤ) : Bool :=
  let G := Nat.gcd (2*S).natAbs (2*B).natAbs
  (List.range (G.sqrt+1)).any fun n =>
    decide (n ∣ G) && (rootTest S B n || rootTest S B (G/n))

private theorem test_divisor {S B : ℤ} {d : ℕ}
    (pass : rootTest S B d = true) {G : ℕ} (hG : 0 < G) (div : d ∣ G) :
    ((List.range (G.sqrt+1)).any fun n =>
      decide (n ∣ G) && (rootTest S B n || rootTest S B (G/n))) = true := by
  obtain ⟨k,hk⟩ := div
  rcases le_total d k with le|le
  · refine List.any_eq_true.mpr ⟨d,List.mem_range.mpr ?_,?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr (hk ▸ Nat.mul_le_mul_left _ le))
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨k,hk⟩,Bool.or_eq_true_iff.mpr (Or.inl pass)⟩
  · refine List.any_eq_true.mpr ⟨k,List.mem_range.mpr ?_,?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr (hk ▸ Nat.mul_le_mul_right _ le))
    · have kp : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h,hk] at hG
      rw [hk,Nat.mul_div_cancel _ kp,pass]
      simp

private theorem quadratic_valid {S B d t c : ℤ} (s : 2 < S) (b : 0 < B)
    (hs : S = d + t) (hb : B = c + d * t) (hc : 2*B = d*c)
    (dn : c ∣ t^2) : quadraticTest S B = true := by
  have root : d^2*(S-d) = B*(d-2) := by
    rw [hs]
    nlinarith only [congrArg (d * ·) hb,hc]
  have lo := root_bound s b root
  have dv : d ∣ 2*S := by
    by_cases h : t = 0
    · simp [hs,h]
    obtain ⟨k,hk⟩ := dn
    have e : (d-2)*c = 2*d*t := by nlinarith only [hb,hc]
    have r : (d-2)*t = 2*d*k := by
      apply mul_right_cancel₀ h
      calc
        (d-2)*t*t = (d-2)*c*k := by rw [mul_assoc, ←sq, hk]; ring
        _ = 2*d*k*t := by rw [e]; ring
    exact ⟨2+t-2*k,by nlinarith only [r,hs]⟩
  have good : rootTest S B d.natAbs = true := by
    simp only [rootTest,Int.natAbs_of_nonneg (show 0 ≤ d by omega),decide_eq_true_eq]
    refine ⟨lo,root,?_⟩
    rwa [Int.ediv_eq_of_eq_mul_right (by omega : d ≠ 0) hc,hs,add_sub_cancel_left]
  exact test_divisor good (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd
    (Int.natAbs_dvd_natAbs.mpr dv) (Int.natAbs_dvd_natAbs.mpr ⟨c,hc⟩))

def test (S B : ℤ) : Bool :=
  if S ≤ 126 then censusCodegrees (quartic S B) else
    (Factor.cub (-S) B (-(2*B))).dNumber || quadraticTest S B

theorem test_of_sieve {S B : ℤ} (s : 2 < S) (b : 0 < B)
    (passes : ordinaryCodegreeSieve (quartic S B) = true) : test S B = true := by
  unfold test
  split
  · rwa [censusCodegrees_eq]
  rename_i large
  apply Bool.or_eq_true_iff.mpr
  refine or_iff_not_imp_left.mpr fun bad => ?_
  obtain ⟨d,t,c,m,hs,hb,hc⟩ := linear_quad passes (complement s) bad
  by_cases h : c ∣ t^2
  · exact quadratic_valid s b hs hb hc h
  obtain ⟨e,f,rfl,rfl⟩ := quad_split passes m h
  exact (large (split_bound s b hs hb hc)).elim

end Papers.Rank4.FixedCubic
