/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinarySearch
public import CatLib.Classification.RankFour.SphericalDescent
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Canonical numbering of the three nonunit simples -/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

def relabel (k : Fin 6) (p : Parameters) : Parameters :=
  (relabelings p)[k.val]'(by simp [relabelings])

/-- The six permutations of the nonunit labels, extended by fixing the unit. -/
def labelPerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, Equiv.swap 2 3, Equiv.swap 1 2,
    (Equiv.swap 1 2).trans (Equiv.swap 1 3),
    (Equiv.swap 1 3).trans (Equiv.swap 1 2), Equiv.swap 1 3]

theorem labelPerm_zero (k : Fin 6) : labelPerm k 0 = 0 := by fin_cases k <;> rfl

/-- The ten coefficients read in the new numbering agree with the corresponding
permutation used by the executable census. -/
theorem read_permuted_tensor (k : Fin 6) (p : Parameters) :
    Parameters.read (fun i j l => p.tensor (labelPerm k i) (labelPerm k j) (labelPerm k l)) =
      relabel k p := by
  fin_cases k <;> rfl

theorem mem_relabelings (p q : Parameters) : q ∈ relabelings p ↔ ∃ k, q = relabel k p := by
  constructor
  · intro h
    obtain ⟨i,hi,hq⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i,by simpa [relabelings] using hi⟩,hq.symm⟩
  · rintro ⟨i,rfl⟩
    exact List.getElem_mem ..

private theorem relabel_closed (j k : Fin 6) (p : Parameters) :
    ∃ i : Fin 6, relabel j (relabel k p) = relabel i p := by
  let compose : Fin 6 → Fin 6 → Fin 6 :=
    ![![0,1,2,3,4,5],
      ![1,0,3,2,5,4],
      ![2,4,0,5,1,3],
      ![3,5,1,4,0,2],
      ![4,2,5,0,3,1],
      ![5,3,4,1,2,0]]
  refine ⟨compose j k,?_⟩
  fin_cases j <;> fin_cases k <;> rfl

theorem exists_canonical_relabel (p : Parameters) : ∃ k, canonical (relabel k p) = true := by
  obtain ⟨k,_,hk⟩ := Set.exists_min_image (Set.univ : Set (Fin 6))
    (fun j => labelKey (relabel j p)) Set.finite_univ Set.univ_nonempty
  refine ⟨k,List.all_eq_true.mpr ?_⟩
  intro q hq
  obtain ⟨j,rfl⟩ := (mem_relabelings _ _).mp hq
  obtain ⟨i,hi⟩ := relabel_closed j k p
  rw [hi]
  exact decide_eq_true (hk i (Set.mem_univ _))

theorem canonical_minimum {p : Parameters} (hp : canonical p = true) :
    p.b ≤ p.c ∧ p.b ≤ p.d ∧ p.b ≤ p.f ∧ p.b ≤ p.h ∧ p.b ≤ p.i := by
  have h (i : Fin 6) : p.b ≤ (relabel i p).b := by
    have hle := of_decide_eq_true (List.all_eq_true.mp hp _ ((mem_relabelings ..).mpr ⟨i,rfl⟩))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact List.head_le_of_lt hlt
    · exact le_of_eq (List.cons.inj heq).1
  exact ⟨h 1,h 2,h 4,h 3,h 5⟩

end Papers.Rank4
