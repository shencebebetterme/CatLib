/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Cobordism.Equivariant.FibreLiftEquivalence
public import CatLib.HigherCategory.Cobordism.Equivariant.OrbitLift

@[expose] public section
/-! # Equivariant maps out of free simplicial sets are homotopy invariant -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {G P P' Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G P'] [ModObj G Y]

/-- The identity is equivariant. -/
theorem isModHom_id : IsModHom G (𝟙 P) :=
  (isModHom_iff_smulApp G P P _).2 fun _ _ _ => rfl

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
  Function.Injective fun g : G.obj c => smulApp G P g p)

include hfree

end CobordismLow
