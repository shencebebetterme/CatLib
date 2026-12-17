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

theorem mem_ordinaryCensus (bound : ℕ) (limit : ℤ) (p : Parameters) :
    p ∈ ordinaryCensus bound limit ↔ OrdinaryCandidate bound limit p := by
  simp only [ordinaryCensus, ordinarySlice, List.bind_eq_flatMap, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq, mem_diagonalDomain, mem_rowSolutions]
  constructor
  · rintro ⟨b,hb,c,⟨hc,hbc⟩,d,⟨hd,hbd⟩,e,he,f,⟨hf,hbf⟩,a,⟨ha,hbudget⟩,q,⟨hs,hassoc⟩,hp⟩
    split_ifs at hp with hcut
    · change p ∈ [q] at hp
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hg,hh,hi,hj⟩ := hs
      exact ⟨⟨ha,hb,hc,hd,he,hf,hg,hh.1,hi.1,hj⟩,⟨hbc,hbd,hbf,hh.2,hi.2⟩,
        hbudget,hassoc,Bool.and_eq_true_iff.mp hcut⟩
    · exact False.elim (List.not_mem_nil hp)
  · rintro ⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩,⟨hbc,hbd,hbf,hbh,hbi⟩,hbudget,hassoc,hcan,hcut⟩
    refine ⟨p.b,hb,p.c,⟨hc,hbc⟩,p.d,⟨hd,hbd⟩,p.e,he,p.f,⟨hf,hbf⟩,p.a,⟨ha,hbudget⟩,
      p,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,hg,?_,?_,hj⟩,hassoc⟩,?_⟩
    · exact ⟨hh,hbh⟩
    · exact ⟨hi,hbi⟩
    · simp [hcan,hcut]

end Papers.Rank4
