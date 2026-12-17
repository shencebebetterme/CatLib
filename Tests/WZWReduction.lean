/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:56:14 +08:00
-/
import CatLib.Modular.WZW.Reduction

/-! # Clients of the affine reduction and normalized character basis -/

open CatLib CatLib.WZW CatLib.LieTheory.Affine
noncomputable section
variable (t : DynkinType) (k : ℕ) (w : t.WeylGroup)
  (a : Fin t.rank → ℕ) (b : Weight t k)

example (h : t.affineRelated k w a b.val) :
    t.foldWeights k (Finsupp.single a 1) = Finsupp.single b (sign (t.rootPairing ℝ) w) :=
  t.foldWeights_regular k w a b h

example (h : t.affineRelated k w a a) (hs : sign (t.rootPairing ℝ) w = -1) :
    t.foldWeights k (Finsupp.single a 1) = 0 :=
  t.foldWeights_wall k w a h hs

example :
    t.foldWeightsEquiv k (Submodule.Quotient.mk (Finsupp.single b.val 1)) = Finsupp.single b 1 :=
  (t.foldWeightsEquiv_mk k _).trans (t.foldWeights_alcove k b)

example : t.characterBasis k b (Weight.vacuum t k) = (b.qdim : ℂ) := by
  rw [t.characterBasis_apply, t.character_qdim]

example : t.character k a ≠ 0 ↔ ∃ v, ∃ c : Weight t k, t.affineRelated k v a c.val :=
  t.character_ne_zero_iff k a

example : (DynkinType.E₈.characterBasis 1) (Weight.vacuum _ _) = 1 := by
  rw [DynkinType.characterBasis_apply, DynkinType.character_vacuum]

#print axioms VerlindePresentation.linearPresentation
#print axioms VerlindePresentation.quotient
#print axioms DynkinType.affineRelated_unique
#print axioms DynkinType.affine_reduce
#print axioms DynkinType.alternant_reduce
#print axioms DynkinType.foldWeightsEquiv
#print axioms DynkinType.characterBasis
#print axioms DynkinType.character_qdim
#print axioms DynkinType.character_quotient
