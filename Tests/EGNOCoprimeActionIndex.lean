/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:14:28 +08:00
-/
import CatLib.GroupTheory.CoprimeActionIndex
import Mathlib.GroupTheory.PGroup

open Subgroup CatLib

example {S : Type*} [Group S] [Finite S] [IsSimpleGroup S] {H J : Subgroup S}
    (cop : H.index.Coprime J.index) (proper : J ≠ ⊤) {N : Subgroup H} [N.Normal]
    (ne : N ≠ ⊥) {p : ℕ} [hp : Fact p.Prime] (pn : IsPGroup p N) : p ∣ J.index := by
  by_contra nd
  obtain ⟨n, hn⟩ := pn.exists_card_eq
  apply not_coprime_normal_index cop proper ne
  rw [hn]
  exact (hp.out.coprime_iff_not_dvd.mpr nd).pow_left n

#print axioms CatLib.relIndex_eq_of_coprime_indices
#print axioms CatLib.le_core_of_coprime_indices
#print axioms CatLib.not_coprime_normal_index
