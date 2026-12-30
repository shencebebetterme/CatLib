/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:10:02 +08:00
-/
import CatLib.TwoCategory.Modules.Decomposition

/-! Testing the actual orbit summands and the comparison of their direct sum. -/

noncomputable section
namespace ModCatDecompositionTests
open CategoryTheory CatLib CatLib.TwoCategory
open CatLib.TwoCategory.ModCat
universe u t

variable {k : Type u} [Field k] {C : Type t} [Category.{u} C]

section Components
variable [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [EnoughProjectives C] (M : ModCat.{u,u+1} k C)
  {ι : Type} [Finite ι] (e : ι ≃ ActionOrbit k M.exactAction)

example : (OrbitSum.assemble M e).obj.toFunctor.EssSurj := inferInstance
example : (OrbitSum.split M e).obj.toFunctor.Faithful := inferInstance
example : OrbitSum.split M e ≫ OrbitSum.assemble M e ≅ 𝟙 M :=
  OrbitSum.splitAssemble M e
example (i : ι) :
    (OrbitSum.decomposition M e).π i ≅ OrbitSum.projection M (e i) :=
  OrbitSum.splitProjection M e i
example (i : ι) :
    (OrbitSum.decomposition M e).ι₀ i ≅ M.componentInclusion (e i) :=
  OrbitSum.restriction M e i
example : Nonempty (CatLib.TwoCategory.DirectSum (OrbitSum.family M e) M) :=
  ⟨OrbitSum.decomposition M e⟩
example (i j : ι) (h : i ≠ j) :
    Limits.IsZero ((OrbitSum.decomposition M e).ι₀ i ≫ (OrbitSum.decomposition M e).π j) :=
  (OrbitSum.decomposition M e).offDiagonal i j h

end Components

section Simplicity
universe x y z
variable {K : Type z} [Field K] {D : Type t} [Category.{x} D]
  [FiniteMultitensorCategory K D] (A : ModCat.{x,y} K D)

example : SimpleObject A ↔ Nonempty (SimpleClass A) ∧
    IsIndecomposableSemisimpleAction (C := D) (M := A.carrier) :=
  A.simple_iff_indecomposable

end Simplicity

variable [FiniteMultitensorCategory k C] (M : ModCat.{u,u+1} k C)
  {ι : Type} [Finite ι] (e : ι ≃ ActionOrbit k M.exactAction)

example : HasSimpleDecompositions (ModCat.{u,u+1} k C) := ModCat.hasSimpleDecompositions
example (i : ι) : SimpleObject (OrbitSum.family M e i) := simple_component M (e i)
#print axioms ModCat.component
#print axioms ModCat.simple_iff_nonzero_indecomposable
#print axioms ModCat.simple_of_indecomposable
#print axioms ModCat.simple_component
#print axioms OrbitSum.diagonal
#print axioms OrbitSum.offDiagonal
#print axioms OrbitSum.split_isEquivalence
#print axioms OrbitSum.splitProjection
#print axioms OrbitSum.splitComparison
#print axioms OrbitSum.roundTrip
#print axioms OrbitSum.assemble_isEquivalence
#print axioms OrbitSum.restriction
#print axioms OrbitSum.splitAssemble
#print axioms OrbitSum.equivalence
#print axioms OrbitSum.decomposition
#print axioms ModCat.hasSimpleDecompositions

end ModCatDecompositionTests
