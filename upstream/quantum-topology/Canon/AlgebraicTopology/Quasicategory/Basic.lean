/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

@[expose] public section
universe u

open CategoryTheory CartesianMonoidalCategory Limits Simplicial

namespace SSet

def trivialFibrations : MorphismProperty SSet.{u} :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp

noncomputable def homSpace (X : SSet.{u}) (x y : X _⦋0⦌) : SSet.{u} :=
  pullback
    (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X))
    (lift (const (X := Δ[0]) x) (const y))

end SSet
