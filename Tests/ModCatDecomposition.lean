/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:10:02 +08:00
-/
import CatLib.TwoCategory.Modules.Decomposition

/-! Testing the actual orbit summands and the comparison of their direct sum. -/

namespace ModCatDecompositionTests
open CategoryTheory CatLib CatLib.TwoCategory
open CatLib.TwoCategory.ModCat
universe u t

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type t} [Category.{u} C]
  [MultifusionCategory k C] (M : ModCat.{u,u+1} k C)
  {n : ℕ} (e : Fin n ≃ ActionOrbit k M.exactAction)

example : HasSimpleDecompositions (ModCat.{u,u+1} k C) := ModCat.hasSimpleDecompositions
example (i : Fin n) : SimpleObject (OrbitSum.family M e i) := simple_component M (e i)
example : Nonempty (CatLib.TwoCategory.DirectSum (OrbitSum.family M e) M) :=
  ⟨OrbitSum.decomposition M e⟩
example (i j : Fin n) (h : i ≠ j) :
    Limits.IsZero ((OrbitSum.decomposition M e).ι₀ i ≫ (OrbitSum.decomposition M e).π j) :=
  (OrbitSum.decomposition M e).offDiagonal i j h

#print axioms ModCat.component
#print axioms ModCat.simple_of_indecomposable
#print axioms ModCat.simple_component
#print axioms OrbitSum.diagonal
#print axioms OrbitSum.offDiagonal
#print axioms OrbitSum.split_faithful
#print axioms OrbitSum.roundTrip
#print axioms OrbitSum.assemble_essSurj
#print axioms OrbitSum.equivalence
#print axioms OrbitSum.decomposition
#print axioms ModCat.hasSimpleDecompositions

end ModCatDecompositionTests
