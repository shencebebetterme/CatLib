/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:16:26 +08:00
-/
module

import CatLib.TensorCategory.Extension.ComparisonClasses
import CatLib.TensorCategory.Extension.Trivial
import CatLib.FusionCategory.Center.Linear
import CatLib.Models.FiniteVectorSpaces.Fusion

/-! # Comparing categorical lifts on the Drinfeld center and on Vec -/

open CategoryTheory CatLib CatLib.BraidedAutEquivClass

universe u v
variable {k : Type u} [Field k]

/-- For a given outer action on `Z(C)`, the vanishing of `O₃` makes the
multiplication classes equivalent to twisted `H²`. -/
example {C : Type u} [Category.{v} C] [FusionCategory k C] {G : Type (max u v)} [Group G]
    (ρ : G →* BraidedAutEquivClass k (Center C)) (R : Representatives ρ) (h : obstruction₃ ρ = 0) :
    Nonempty (Quotient (Representatives.Coherent.isomorphism R) ≃
      groupCohomology (twistedCoefficients (coefficients ρ)) 2) :=
  R.classification_of_vanishing h

section Vec
variable (k : Type u) [Field k] (G : Type (u+1)) [Group G]

private noncomputable def origin : (trivialRepresentatives k G (FGModuleCat.{u} k)).Coherent :=
  ⟨trivialComparisons k G _, trivial_associative k G _⟩

/-- Every cohomology coordinate can be realized by a coherent multiplication system. -/
example (ξ : groupCohomology (twistedCoefficients
    (coefficients (1 : G →* BraidedAutEquivClass k (FGModuleCat.{u} k)))) 2) :
    ∃ n, (origin k G).coordinate n = ξ :=
  (origin k G).coordinate_surjective ξ

/-- The lifted trivial action on `Vec` has coordinate zero. -/
example : (origin k G).coordinate (origin k G) = 0 := (origin k G).coordinate_self

/-- Twisting by any two-cocycle preserves the underlying identity functors. -/
example {j : G → G → TensorIdentityAut (FGModuleCat.{u} k)}
    (hj : IsTwistedTwoCocycle
      (coefficients (1 : G →* BraidedAutEquivClass k (FGModuleCat.{u} k))) j)
    (g : G) (V : FGModuleCat.{u} k) :
    letI := ((origin k G).twist hj).property.action
    (CategoricalGroupAction.act (FGModuleCat.{u} k) g).obj V = V := rfl

end Vec

#print axioms CatLib.BraidedAutEquivClass.Representatives.Comparisons.Multiplicative.unit
#print axioms CatLib.BraidedAutEquivClass.Representatives.Coherent.coordinate_eq_iff
#print axioms CatLib.BraidedAutEquivClass.Representatives.Coherent.vadd_mk
#print axioms CatLib.BraidedAutEquivClass.Representatives.Coherent.vsub_mk
#print axioms CatLib.BraidedAutEquivClass.Representatives.classification_of_vanishing
