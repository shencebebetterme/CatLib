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

/-- The optimized search enumerates precisely the associative tensors with
the specified entries. This applies to ordinary and signed searches alike. -/
theorem mem_search (D : Domains) (p : Parameters) :
    p ∈ search D ↔ D.Admits p ∧ Associative p.tensor := by
  have heq : Associative p.tensor ↔ p.equations := selfDual_associative_iff ..
  rw [heq]
  simp only [search, rowSolutions, List.bind_eq_flatMap, List.mem_flatMap, mem_solveLinear]
  constructor
  · rintro ⟨b,hb,c,hc,d,hd,e,he,f,hf,a,ha,h,⟨hh,_⟩,g,⟨hg,_⟩,i,⟨hi,_⟩,j,⟨hj,_⟩,hp⟩
    split_ifs at hp with eqs
    · change p ∈ [_] at hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩,eqs⟩
    · exact False.elim (List.not_mem_nil hp)
  · rintro ⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩,eqs⟩
    have ⟨e₁,e₂,e₃,e₄,_,_⟩ := eqs
    refine ⟨p.b,hb,p.c,hc,p.d,hd,p.e,he,p.f,hf,p.a,ha,p.h,⟨hh,?_⟩,p.g,⟨hg,?_⟩,
      p.i,⟨hi,?_⟩,p.j,⟨hj,?_⟩,?_⟩
    · linear_combination p.c*p.e*e₁ - p.b*p.e*e₂ + p.b*p.c*e₃
    · linarith
    · linarith
    · linarith
    · change p ∈ (if p.equations then [p] else [])
      simp [eqs]

end Papers.Rank4
