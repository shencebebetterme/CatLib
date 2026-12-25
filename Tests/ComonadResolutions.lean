/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:32:15 +08:00
-/
import papers.P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology.Main

/-! # Comparison over a comonad on a preadditive category -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] (G : Comonad C)

example {X : C} (r : IsSplitEpi (G.ε.app X)) : ∃ Y, Nonempty (Retract X (G.obj Y)) :=
  (CatLib.Bar.split_iff_retract G).mp r

-- The functor underlying G need not be additive for this comparison.
example [Preadditive C] (P : Augmented C) (h : P.ComonadResolves G) :
    HomotopyEquiv P.chains (CatLib.Bar.augmented G.ε (P.obj 0)).chains :=
  h.homotopyEquiv (CatLib.Bar.comonadResolves G _) (Iso.refl _)

#print axioms CatLib.Bar.split_free
#print axioms CatLib.Bar.split_iff_retract
#print axioms CatLib.Bar.split_of_projective
#print axioms CatLib.Bar.d_comp_d
#print axioms CatLib.Bar.fill
#print axioms CatLib.Bar.comonadResolves
#print axioms CatLib.Bar.freeHomotopy_contract
#print axioms Augmented.ExactFor.exists_map
#print axioms Augmented.ExactFor.homotopic
#print axioms Augmented.ComonadResolves.homotopyEquiv
#print axioms Augmented.ComonadResolves.homologyIso
#print axioms Augmented.ComonadResolves.cohomologyIso
#print axioms CatLib.Bar.homologyFunctor
#print axioms CatLib.Bar.cohomologyFunctor
#print axioms CatLib.Bar.homologyComparison
#print axioms CatLib.Bar.cohomologyComparison
#print axioms CatLib.Bar.contract_section
#print axioms CatLib.Bar.homology_isZero
#print axioms CatLib.Bar.cohomology_isZero
#print axioms Augmented.ComonadResolves.representableEquiv
#print axioms CatLib.Bar.changeComonad
#print axioms CatLib.Bar.compositeResolves
#print axioms CatLib.Bar.compositeEquiv
#print axioms CatLib.Bar.algebraIso
#print axioms MonadBar.nonhomogeneousD_apply
#print axioms MonadBar.nonhomogeneousIso
