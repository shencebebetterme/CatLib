import CatLib.FusionCategory.Grading.PicardAssociativity

/-! Balanced reassociation and the monoidal comparison maps on the center. -/

open CategoryTheory CatLib
noncomputable section

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] (P : PicardMultiplication k G C)

example (a : P.Reassociation) (h : P.CompatibleReassociation a) : P.CoherentTranslations :=
  h.coherentTranslations

example (t : P.centerRepresentatives.Comparisons)
    (h : P.RealizesComparisons t) (q : P.HasTripleComparisons) :
    t.Associative ↔ ∃ a : P.Reassociation, P.CompatibleReassociation a :=
  h.associative_iff_reassociation q

#print axioms CatLib.BalancedBifunctor.IsReassociation.central
#print axioms CatLib.BalancedBifunctor.IsReassociation.removeTarget
#print axioms CatLib.BimoduleTensorProduct.comparisonProduct_intertwines
#print axioms CatLib.BimoduleTensorProduct.preservedBy_reassociation
#print axioms CatLib.PicardMultiplication.RealizesComparisons.associative_iff
#print axioms CatLib.PicardMultiplication.CompatibleReassociation.coherentTranslations
#print axioms CatLib.PicardMultiplication.RealizesComparisons.associative_iff_reassociation
#print axioms CatLib.PicardMultiplication.exists_reassociation_of_obstruction₃_eq_zero
