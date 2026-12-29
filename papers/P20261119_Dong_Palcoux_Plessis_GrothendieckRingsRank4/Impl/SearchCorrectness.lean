/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchAlgorithm

/-! # Soundness and completeness of the rank-four tensor enumeration -/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

theorem mem_solveLinear {domain : List ℤ} {u r z : ℤ} :
    z ∈ solveLinear domain u r ↔ z ∈ domain ∧ u*z = r := by
  by_cases hu : u = 0
  · subst u
    by_cases hr : r = 0 <;> simp [solveLinear, hr, eq_comm]
  · constructor
    · unfold solveLinear
      simp only [ite_eq_right hu]
      split_ifs with h
      · intro hz
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨h.2, h.1⟩
      · simp
    · rintro ⟨hz, rfl⟩
      simp [solveLinear, hu, Int.mul_ediv_cancel_left _ hu, hz]

set_option maxHeartbeats 600000 in
/-- The optimized search enumerates precisely the associative tensors with
the specified entries. This applies to ordinary and signed searches alike. -/
theorem mem_search (D : Domains) (p : Parameters) :
    p ∈ search D ↔ D.Admits p ∧ Associative p.tensor := by
  have heq : Associative p.tensor ↔ p.equations := selfDual_associative_iff ..
  rw [heq]
  simp only [search, rowSolutions, List.bind_eq_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨b,hb,c,hc,d,hd,e,he,f,hf,a,ha,h,hh,i,hi,g,hg,j,hj,hp⟩
    split_ifs at hp with eqs
    · change p ∈ [_] at hp
      obtain rfl := List.mem_singleton.mp hp
      refine ⟨⟨ha,hb,hc,hd,he,hf,?_,?_,?_,?_⟩,eqs⟩
      · split_ifs at hg <;> exact (mem_solveLinear.mp hg).1
      · split_ifs at hh <;> exact (mem_solveLinear.mp hh).1
      · split_ifs at hi <;> exact (mem_solveLinear.mp hi).1
      · split_ifs at hj <;> exact (mem_solveLinear.mp hj).1
    · exact False.elim (List.not_mem_nil hp)
  · rintro ⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩,eqs⟩
    have ⟨one,two,three,four,five,six⟩ := eqs
    refine ⟨p.b,hb,p.c,hc,p.d,hd,p.e,he,p.f,hf,p.a,ha,p.h,?_,p.i,?_,p.g,?_,p.j,?_,?_⟩
    · split_ifs with b c <;> refine mem_solveLinear.mpr ⟨hh,?_⟩
      · rw [b] at one ⊢
        linear_combination one
      · rw [c] at two ⊢
        linear_combination two
      · linear_combination p.c*p.e*one - p.b*p.e*two + p.b*p.c*three
    · split_ifs with c bc <;> refine mem_solveLinear.mpr ⟨hi,?_⟩
      · linear_combination two
      · rw [not_ne_iff.mp c,bc.1] at two ⊢
        linear_combination two
      · rw [not_ne_iff.mp c] at four ⊢
        linear_combination four
    · split_ifs with b he <;> refine mem_solveLinear.mpr ⟨hg,?_⟩
      · linear_combination one
      · rw [he.1,he.2] at six
        linear_combination six
      · linear_combination -three
    · split_ifs <;> refine mem_solveLinear.mpr ⟨hj,?_⟩
      · linear_combination four
      · linear_combination five
      · linear_combination six
    · change p ∈ (if p.equations then [p] else [])
      simp [eqs]

end Papers.Rank4
