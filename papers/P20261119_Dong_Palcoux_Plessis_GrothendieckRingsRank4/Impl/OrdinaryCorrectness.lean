/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinarySearch

/-! # Correctness of the ordinary census optimizations -/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

theorem mem_entryDomain {x : ℤ} {m : ℕ} :
    x ∈ entryDomain m ↔ 0 ≤ x ∧ x ≤ m := by
  simp only [entryDomain, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩
    change 0 ≤ (k : ℤ) ∧ (k : ℤ) ≤ m
    omega
  · intro h
    exact ⟨x.toNat, by omega, Int.toNat_of_nonneg h.1⟩

theorem mem_diagonalDomain {x n : ℤ} {m : ℕ} :
    x ∈ diagonalDomain m n ↔ x ∈ entryDomain m ∧ x^2 ≤ n := by
  by_cases hn : n < 0
  · simp only [diagonalDomain, ite_eq_left hn, List.not_mem_nil, false_iff, not_and]
    intro _ h
    linarith [sq_nonneg x]
  · simp only [diagonalDomain, ite_eq_right hn, mem_entryDomain, Nat.cast_min, le_min_iff]
    constructor
    · rintro ⟨hx,hm,hs⟩
      have hsn : x.toNat ≤ n.toNat.sqrt := by omega
      have hsq := Nat.le_sqrt'.mp hsn
      have hc : (x.toNat : ℤ)^2 ≤ (n.toNat : ℤ) := by exact_mod_cast hsq
      exact ⟨⟨hx,hm⟩, by simpa [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg (le_of_not_gt hn)] using hc⟩
    · rintro ⟨⟨hx,hm⟩,hs⟩
      have hn' := Int.toNat_of_nonneg (le_of_not_gt hn)
      have hx' := Int.toNat_of_nonneg hx
      have hsq : x.toNat^2 ≤ n.toNat := by exact_mod_cast (show (x.toNat : ℤ)^2 ≤ (n.toNat : ℤ) by
        simpa [hx',hn'] using hs)
      have := Nat.le_sqrt'.mpr hsq
      exact ⟨hx,hm,by omega⟩

theorem mem_rowSolutions (D : Domains) (a b c d e f : ℤ) (p : Parameters) :
    p ∈ rowSolutions D a b c d e f ↔
    (p.a = a ∧ p.b = b ∧ p.c = c ∧ p.d = d ∧ p.e = e ∧ p.f = f ∧
     p.g ∈ D.g ∧ p.h ∈ D.h ∧ p.i ∈ D.i ∧ p.j ∈ D.j) ∧ Associative p.tensor := by
  let R := {D with a := [a], b := [b], c := [c], d := [d], e := [e], f := [f]}
  have h := mem_search R p
  simpa [search, R, Domains.Admits, List.bind_eq_flatMap, rowSolutions] using h

/-- The explicit predicates imposed by normalization and the two dimension tests. -/
def OrdinaryCandidate (bound : ℕ) (limit : ℤ) (p : Parameters) : Prop :=
  (ordinaryDomains bound).Admits p ∧
  (p.b ≤ p.c ∧ p.b ≤ p.d ∧ p.b ≤ p.f ∧ p.b ≤ p.h ∧ p.b ≤ p.i) ∧
  p.a^2 ≤ rowBudget limit p.b p.c p.d p.e p.f ∧
  Associative p.tensor ∧ canonical p = true ∧ belowCutoff p limit = true

private theorem rowFeasible_of_table (p : Parameters) (m : ℕ)
    (dom : (ordinaryDomains m).Admits p)
    (ht : p.equations) (bl : p.b≤p.h ∧ p.b≤p.i) : rowFeasible m p.b p.c p.d p.e p.f=true := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := dom
  have bounds {v : ℤ} (hv : v ∈ entryDomain m) := mem_entryDomain.mp hv
  obtain ⟨a0,am⟩ := bounds a
  obtain ⟨b0,bm⟩ := bounds b
  obtain ⟨c0,cm⟩ := bounds c
  obtain ⟨d0,dm⟩ := bounds d
  obtain ⟨e0,em⟩ := bounds e
  obtain ⟨f0,fm⟩ := bounds f
  obtain ⟨g0,gm⟩ := bounds g
  obtain ⟨h0,hm⟩ := bounds h
  obtain ⟨i0,im⟩ := bounds i
  obtain ⟨j0,jm⟩ := bounds j
  obtain ⟨one,two,_,four,_,_⟩ := ht
  have H : p.e*(p.d+p.f)+p.b*p.c=p.a*p.e+p.b*p.h+p.c*p.i := by linear_combination -two
  have G : p.b^2+p.d^2+p.e^2-1=p.a*p.d+p.b*p.g+p.c*p.h := by linear_combination -one
  have J : p.c^2+p.e^2+p.f^2-1=p.a*p.f+p.b*p.i+p.c*p.j := by linear_combination -four
  unfold rowFeasible
  apply decide_eq_true
  rw [H,G,J]
  have upper (x y z u v w : ℤ) (xu : x≤m) (yu : y≤m) (zu : z≤m) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) :
      x*u+v*y+w*z≤m*(u+v+w) := by
    linarith only [mul_le_mul_of_nonneg_right xu hu,mul_le_mul_of_nonneg_left yu hv,mul_le_mul_of_nonneg_left zu hw]
  refine ⟨?_,upper _ _ _ _ _ _ am hm im e0 b0 c0,?_,upper _ _ _ _ _ _ am gm hm d0 b0 c0,
    ?_,upper _ _ _ _ _ _ am im jm f0 b0 c0⟩
  · linarith only [mul_nonneg a0 e0,mul_le_mul_of_nonneg_left bl.1 b0,mul_le_mul_of_nonneg_left bl.2 c0]
  · linarith only [mul_nonneg a0 d0,mul_nonneg b0 g0,mul_le_mul_of_nonneg_left bl.1 c0]
  · linarith only [mul_nonneg a0 f0,mul_nonneg c0 j0,mul_le_mul_of_nonneg_left bl.2 b0]

private theorem mem_squareRange {m : ℕ} {x lo budget : ℤ} (dom : x∈entryDomain m)
    (lower : lo≤x) (bound : x^2≤budget) : x∈squareRange lo m budget := by
  have h := mem_diagonalDomain.mpr ⟨dom,bound⟩
  have nz := (sq_nonneg x).trans bound
  have max : x≤(min m budget.toNat.sqrt:ℕ) := by
    simpa [diagonalDomain,not_lt.mpr nz,mem_entryDomain,(mem_entryDomain.mp dom).1] using h
  apply mem_intRange.mpr
  exact ⟨lower,by simpa using max⟩

set_option maxHeartbeats 600000 in
/-- Every ordinary candidate is found by line elimination. In the pivotal
search we may impose the additional test on isolated squares. -/
theorem boundedSlice_complete {p : Parameters} {m : ℕ} {limit : ℤ} {pivotal : Bool}
    (ordinary : OrdinaryCandidate m limit p) (sq : pivotal = true → admissibleSquares p=true) :
    p∈boundedSlice pivotal m limit p.b := by
  obtain ⟨dom,bl,budget,assoc,can,cut⟩ := ordinary
  have eqs : p.equations := (selfDual_associative_iff ..).mp assoc
  have feasible := rowFeasible_of_table p m dom eqs ⟨bl.2.2.2.1,bl.2.2.2.2⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := dom
  have bounds {x : ℤ} (mem : x∈entryDomain m) := mem_entryDomain.mp mem
  have top : p.a≤(min m (rowBudget limit p.b p.c p.d p.e p.f).toNat.sqrt : ℕ) := by
    have hp := (mem_diagonalDomain.mpr ⟨a,budget⟩)
    have pos := (sq_nonneg p.a).trans budget
    simpa [diagonalDomain,not_lt.mpr pos,mem_entryDomain,(bounds a).1] using hp
  have fixed (z : pivotal = true ∧ p.b=0 ∧ p.c=0) : p.a=1 :=
    (of_decide_eq_true (sq z.1)).1 z.2
  have lo : (if pivotal = true ∧ p.b=0 ∧ p.c=0 then 1 else 0) ≤ p.a := by split <;> first | rw [fixed ‹_›] | exact (bounds a).1
  have hi : p.a ≤ (if pivotal = true ∧ p.b=0 ∧ p.c=0 then min 1 ((min m (rowBudget limit p.b p.c p.d p.e p.f).toNat.sqrt : ℕ):ℤ)
      else ((min m (rowBudget limit p.b p.c p.d p.e p.f).toNat.sqrt : ℕ):ℤ)) := by
    split
    · exact le_min (fixed ‹_›).le top
    · exact top
  simp only [boundedSlice,List.bind_eq_flatMap,List.mem_flatMap]
  have base := budget
  unfold rowBudget at base
  have dmin := (sq_le_sq₀ (bounds b).1 (bounds d).1).mpr bl.2.1
  have fmin := (sq_le_sq₀ (bounds b).1 (bounds f).1).mpr bl.2.2.1
  refine ⟨p.c,mem_squareRange c bl.1 ?_,p.d,mem_squareRange d bl.2.1 ?_,
    p.e,mem_squareRange e (bounds e).1 ?_,p.f,mem_squareRange f bl.2.2.1 ?_,?_⟩
  · apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<2)).mpr
    linarith only [base,sq_nonneg p.a,sq_nonneg p.e,dmin,fmin]
  · linarith only [base,sq_nonneg p.a,sq_nonneg p.e,fmin]
  · apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<2)).mpr
    linarith only [base,sq_nonneg p.a,fmin]
  · linarith only [base,sq_nonneg p.a]
  obtain ⟨one,two,three,four,five,six⟩ := eqs
  have pos := (sq_nonneg p.a).trans budget
  simp only [boundedRows,not_lt.mpr pos,decide_false,Bool.false_or,feasible,Bool.not_true,
    Bool.false_eq_true,ite_false,List.bind_eq_flatMap,List.mem_flatMap]
  simp only [Nat.cast_min] at hi
  refine ⟨(p.h,p.a),?_,p.i,mem_solveInterval.mpr ⟨⟨bl.2.2.2.2,(bounds i).2⟩,?_⟩,?_⟩
  · split
    · apply lineSolutions_complete bl.2.2.2.1 (bounds h).2 lo hi
      simp only [‹p.b=0›,zero_pow (by decide : 2≠0),zero_mul] at one
      linear_combination one
    · apply lineSolutions_complete bl.2.2.2.1 (bounds h).2 lo hi
      linear_combination p.b*p.c*three + p.c*p.e*one - p.b*p.e*two
  · linear_combination two
  · refine ⟨p.g,?_,p.j,?_,?_⟩
    · split <;> apply mem_solveInterval.mpr <;> refine ⟨bounds g,?_⟩
      · linear_combination -three
      · linear_combination one
    · split_ifs <;> apply mem_solveInterval.mpr <;> refine ⟨bounds j,?_⟩
      · linear_combination four
      · linear_combination five
      · linear_combination six
    · change p∈(if p.equations ∧ canonical p=true ∧ (pivotal = true → admissibleSquares p=true) ∧
          belowCutoffEntries p limit=true then [p] else [])
      rw [ite_eq_left ⟨(selfDual_associative_iff ..).mp assoc,can,sq,by rwa [belowCutoffEntries_eq]⟩]
      exact List.mem_singleton_self _

private theorem squareRange_bounds {m : ℕ} {x lo budget : ℤ} (lo0 : 0 ≤ lo)
    (mem : x ∈ squareRange lo m budget) : x ∈ entryDomain m ∧ lo ≤ x := by
  obtain ⟨l,h⟩ := mem_intRange.mp mem
  exact ⟨mem_entryDomain.mpr ⟨lo0.trans l,h.trans (min_le_left ..)⟩,l⟩

set_option maxHeartbeats 600000 in
private theorem ordinarySlice_sound {m : ℕ} {limit b : ℤ} {p : Parameters}
    (hb : b ∈ entryDomain m) (mem : p ∈ ordinarySlice m limit b) :
    OrdinaryCandidate m limit p := by
  have b0 := (mem_entryDomain.mp hb).1
  simp only [ordinarySlice,boundedSlice,List.bind_eq_flatMap,List.mem_flatMap] at mem
  obtain ⟨c,hc,d,hd,e,he,f,hf,mem⟩ := mem
  obtain ⟨cdom,bc⟩ := squareRange_bounds b0 hc
  obtain ⟨ddom,bd⟩ := squareRange_bounds b0 hd
  have edom := (squareRange_bounds le_rfl he).1
  obtain ⟨fdom,bf⟩ := squareRange_bounds b0 hf
  unfold boundedRows at mem
  dsimp only at mem
  split at mem
  · exact False.elim (List.not_mem_nil mem)
  next good =>
    have nonneg : 0 ≤ rowBudget limit b c d e f := by
      simp only [Bool.or_eq_true,decide_eq_true_eq] at good
      exact le_of_not_gt fun h => good (Or.inl h)
    simp only [Bool.false_eq_true,false_and,ite_false,List.bind_eq_flatMap,List.mem_flatMap] at mem
    obtain ⟨⟨h,a⟩,line,i,hi,g,hg,j,hj,mem⟩ := mem
    have box : (b ≤ h ∧ h ≤ m) ∧
        (0 ≤ a ∧ a ≤ min (m:ℤ) ((rowBudget limit b c d e f).toNat.sqrt:ℤ)) := by
      split at line <;> exact lineSolutions_bounds line
    have diagonal : a ∈ diagonalDomain m (rowBudget limit b c d e f) := by
      rw [diagonalDomain,ite_eq_right (not_lt.mpr nonneg),mem_entryDomain,Nat.cast_min]
      exact box.2
    obtain ⟨adom,budget⟩ := mem_diagonalDomain.mp diagonal
    have hdom := mem_entryDomain.mpr ⟨b0.trans box.1.1,box.1.2⟩
    obtain ⟨⟨bi,im⟩,_⟩ := mem_solveInterval.mp hi
    have idom := mem_entryDomain.mpr ⟨b0.trans bi,im⟩
    have gdom : g ∈ entryDomain m := by
      split at hg <;> exact mem_entryDomain.mpr (mem_solveInterval.mp hg).1
    have jdom : j ∈ entryDomain m := by
      split_ifs at hj <;> exact mem_entryDomain.mpr (mem_solveInterval.mp hj).1
    split at mem
    next ok =>
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨⟨adom,hb,cdom,ddom,edom,fdom,gdom,hdom,idom,jdom⟩,
        ⟨bc,bd,bf,box.1.1,bi⟩,budget,(selfDual_associative_iff ..).mpr ok.1,
        ok.2.1,by simpa only [belowCutoffEntries_eq] using ok.2.2.2⟩
    next => exact False.elim (List.not_mem_nil mem)

theorem mem_ordinaryCensus (bound : ℕ) (limit : ℤ) (p : Parameters) :
    p ∈ ordinaryCensus bound limit ↔ OrdinaryCandidate bound limit p := by
  rw [ordinaryCensus,List.mem_flatMap]
  constructor
  · rintro ⟨b,hb,mem⟩
    exact ordinarySlice_sound hb mem
  · intro candidate
    exact ⟨p.b,candidate.1.2.1,boundedSlice_complete candidate (by simp)⟩

end Papers.Rank4
