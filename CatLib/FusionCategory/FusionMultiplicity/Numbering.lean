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

/-- The category's actual Grothendieck multiplication counts the admissible slots. -/
theorem categoryTable_numbering (e : Fin n ≃ I) (a b c : Fin n) :
    CatLib.categoryTable k (A.numbering e) a b c = Fintype.card {i : M // N.allows (e a) (e b) (e c) i} := by
  let L (i : I) : A.Space := GradedVec.line k i
  let simple (i : I) : Simple (L i) := GradedVec.simple_line k i
  change fusionMultiplicity k (SimpleClass.of (L (e a))).rep (SimpleClass.of (L (e b))).rep
    (SimpleClass.of (L (e c))).rep = _
  rw [fusionMultiplicity_congr k (SimpleClass.repOfIso (L (e a))) (SimpleClass.repOfIso (L (e b)))
    (SimpleClass.repOfIso (L (e c)))]
  exact N.line_multiplicity (e a) (e b) (e c)

end CatLib.FusionMultiplicity.Rules.Recoupling
