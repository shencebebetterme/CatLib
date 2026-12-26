/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The restriction of equivariant maps along a homotopy fixed point of their source.
-/
public import CatLib.HigherCategory.Equivariant.Laws

@[expose] public section
/-! # Restriction along a homotopy fixed point -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

open homotopyFixedPoints (universalSpace)

section Map

variable {G P Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]

/-- The restriction of the equivariant maps out of `P` along an equivariant map `v` from `P'` to
`P`: an equivariant map from `P` to `Y`, or a simplex of such maps, is composed with `v`. -/
def equivariantHom.precomp {P' : SSet.{u}} [ModObj G P']
    (v : (equivariantHom G P' P).toSSet _⦋0⦌) :
    (equivariantHom G P Y).toSSet ⟶ (equivariantHom G P' Y).toSSet where
  app n := ↾fun y =>
    ⟨((equivariantHom G P' P).toSSet.map (n.unop.const ⦋0⦌ 0).op v).1.comp y.1, fun c b g e =>
      (congrArg (y.1.app c b)
        (((equivariantHom G P' P).toSSet.map (n.unop.const ⦋0⦌ 0).op v).2 c b g e)).trans
        (y.2 c b g _)⟩
  naturality n m θ := by
    ext y
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext e
    rfl

end Map

end HigherCat
