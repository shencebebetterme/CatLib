/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Equivariant homotopy of maps between simplicial sets with an action of a simplicial monoid.
-/
public import CatLib.HigherCategory.Equivariant.Laws

@[expose] public section
/-! # Equivariantly homotopic maps -/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

/-- The diagonal action of a simplicial monoid `G` on the product of two simplicial sets on
which it acts: a simplex `g` sends the pair `(p, q)` of simplices of its dimension to
`(g • p, g • q)`. -/
abbrev tensorModObj (G : SSet.{u}) [MonObj G] (P Q : SSet.{u}) [ModObj G P] [ModObj G Q] :
    ModObj G (P ⊗ Q) where
  smul :=
    { app := fun c => ↾fun x => (smulApp G P x.1 x.2.1, smulApp G Q x.1 x.2.2)
      naturality := fun c c' θ => by
        ext x
        exact Prod.ext (map_smulApp G P θ x.1 x.2.1).symm (map_smulApp G Q θ x.1 x.2.2).symm }
  one_smul := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (oneApp_smulApp G P x.2.1) (oneApp_smulApp G Q x.2.2)
  mul_smul := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (mulApp_smulApp G P x.1.1 x.1.2 x.2.1) (mulApp_smulApp G Q x.1.1 x.1.2 x.2.2)

end HigherCat
