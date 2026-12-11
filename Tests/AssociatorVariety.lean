import CatLib.FusionCategory.Deformation.AssociatorPentagon

/-! # Clients of the polynomial associator scheme -/

open CategoryTheory CatLib CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] (N : Rules I M)
    (k K : Type) [Field k] [Field K] [Algebra k K]

example : Algebra.FinitePresentation ℤ (N.AssociatorAlgebra ℤ) :=
  N.associatorAlgebra_finitePresentation ℤ

example (x : N.associatorVariety k K) :
    Nonempty (MonoidalCategory (N.associatorVarietyEquiv k K x).Space) := ⟨inferInstance⟩

example (x : N.associatorVariety k K) {n : ℕ} (e : Fin n ≃ I) (a b c : Fin n) :
    categoryTable K ((N.associatorVarietyEquiv k K x).numbering e) a b c =
      Fintype.card {i : M // N.allows (e a) (e b) (e c) i} :=
  (N.associatorVarietyEquiv k K x).categoryTable_numbering e a b c

example (R : Type) [CommRing R] [Algebra k R] (A : N.Recoupling R) :
    (N.universalAssociator k).map (A.specialize k).toRingHom = A :=
  (N.associatorAlgebraEquiv k R).apply_symm_apply A

#print axioms associatorIdeal_fg
#print axioms mem_associatorVariety
#print axioms associatorVarietyEquiv
#print axioms associatorAlgebra_finitePresentation
#print axioms universalAssociator
#print axioms associatorAlgebraEquiv
#print axioms associatorAlgebraEquiv_comp
#print axioms Recoupling.blockPentagon
