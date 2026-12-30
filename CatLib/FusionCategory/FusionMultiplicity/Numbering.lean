/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Category
public import CatLib.FusionCategory.FusionMultiplicity.Products
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # The numbered Grothendieck table of a recoupling category -/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CatLib
namespace CatLib.FusionMultiplicity.Rules.Recoupling

variable {I : Type z} {M : Type} {k : Type z} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {N : Rules I M} (A : N.Recoupling k) {n : ℕ}

/-- Number the simple isomorphism classes by the homogeneous lines. -/
def numbering (e : Fin n ≃ I) : Fin n ≃ SimpleClass A.Space :=
  e.trans (GradedVec.simpleClassEquiv k)

set_option backward.isDefEq.respectTransparency false in
/-- In the intrinsic degree labelling, tensor multiplicities count the
admissible slots, with no choice of numbering or rigidity required. -/
theorem categoryRule_simpleClassEquiv (a b c : I) :
    categoryRule k A.Space (GradedVec.simpleClassEquiv k a) (GradedVec.simpleClassEquiv k b)
      (GradedVec.simpleClassEquiv k c) = Fintype.card {i : M // N.allows a b c i} := by
  let L (i : I) : A.Space := GradedVec.line k i
  let simple (i : I) : Simple (L i) := GradedVec.simple_line k i
  change fusionMultiplicity k (SimpleClass.of (L a)).rep (SimpleClass.of (L b)).rep
    (SimpleClass.of (L c)).rep = _
  rw [fusionMultiplicity_congr k (SimpleClass.repOfIso (L a)) (SimpleClass.repOfIso (L b))
    (SimpleClass.repOfIso (L c))]
  exact N.line_multiplicity a b c

/-- The category's actual Grothendieck multiplication counts the admissible slots. -/
theorem categoryTable_numbering (e : Fin n ≃ I) (a b c : Fin n) :
    CatLib.categoryTable k (A.numbering e) a b c = Fintype.card {i : M // N.allows (e a) (e b) (e c) i} :=
  A.categoryRule_simpleClassEquiv (e a) (e b) (e c)

end CatLib.FusionMultiplicity.Rules.Recoupling
