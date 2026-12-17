/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:33:26 +08:00
-/
import CatLib.Modular.WZW.TypeE8Linkage

/-! # Shifted linkage and the adjoint products of E₈ -/

open CatLib CatLib.WZW DynkinType CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

example : E₈.level E₈.adjointLabel = 2 := E₈.level_adjointLabel

example (k : ℕ) (a : Weight E₈ (k+2)) (ha : E₈.level a.val = k+2) :
    (∃ b : Weight E₈ k, ∃ w, E₈.affineRelated k w a.val b.val) ↔ 0 < a.val 7 :=
  TypeE8.outer_regular_iff a ha

example (k : ℕ) (a b : Weight E₈ (k+2)) (ha : E₈.level a.val = k+1)
    (hne : a ≠ b) (hk : 1 ≤ k) :
    ∃ Y : E₈.TypeOneModules k, E₈.probeValue k Y a.val ≠ E₈.probeValue k Y b.val := by
  by_contra! h
  obtain ⟨w,hw⟩ := E₈.affineRelated_of_probe k hk _ _ h
  exact hne (TypeE8.first_wall_isolated a b ha w hw)

example (k : ℕ) (hk : 2 ≤ k) (a : Weight E₈ k) (ha : E₈.level a.val = k) :
    ∃ b : Weight E₈ (k+2), E₈.level b.val = k+2 ∧ E₈.character k b.val = -E₈.character k a.val := by
  have e : E₈.level (a.val + (TypeE8.adjoint hk).val) = k+2 := by
    rw [level_add,ha,TypeE8.adjoint_level]
  exact ⟨⟨_,e.le⟩,e,E₈.character_second_pair k a _ ha rfl⟩

#print axioms HasFiniteLength.central_scalar_eq
#print axioms DynkinType.affineRelated_iff_secondLinked
#print axioms Weight.second_extension_split
#print axioms DynkinType.sum_second_pair
#print axioms TypeE8.outer_regular_iff
#print axioms TypeE8.adjoint_decomposition
