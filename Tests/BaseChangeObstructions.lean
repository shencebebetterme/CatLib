/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:56:09 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Two independent obstructions in degree one -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open ModuleObjects Polynomial
universe u
variable (k : Type u) [CommRing k]

example (K : Type u) [CommRing K] [Algebra k K]
    (h : Function.Surjective (baseChange k K (𝟭 (Families.Objects k K)))) : Module.Finite k K :=
  Families.finite_of_surjective h

example (R : Type) [CommRing R] [Nontrivial R] :
    ¬ Function.Surjective (baseChange R R[X] (𝟭 (Families.Objects R ℕ))) :=
  fun h => Families.missing R (h _)

example {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] [HasFiniteBiproducts C] [HasCokernels C]
    (F : C ⥤ D) [F.Additive] [F.Linear k]
    (h : ∀ (L : Type u) [Ring L] [Algebra k L] [Module.Finite k L] [Module.Free k L],
      Function.Surjective (baseChange k L F))
    (K : Type*) [Ring K] [Algebra k K] [Module.Finite k K] [Module.Projective k K] :
    Function.Bijective (baseChange k K F) := by
  have := (flat_iff_surjective k F).mpr h
  exact (flatEquiv k K F).bijective

example : ¬ Function.Surjective (baseChange ℤ (Relations.Test (fun _ : Fin 1 => (2 : ℤ)))
    (𝟭 (ModuleCat.{0} (ZMod 2)))) := PositiveCharacteristic.counterexample.2.2

#print axioms ModuleObjects.Families.hypotheses
#print axioms ModuleObjects.Families.diagonal
#print axioms ModuleObjects.Families.diagonal_value
#print axioms ModuleObjects.Families.tmul_value
#print axioms ModuleObjects.Families.finite_span
#print axioms ModuleObjects.Families.finite_of_surjective
#print axioms ModuleObjects.Families.missing
#print axioms ModuleObjects.Families.counterexample
#print axioms ModuleObjects.Relations.Test
#print axioms ModuleObjects.Relations.coordinates
#print axioms ModuleObjects.Relations.commutator_v
#print axioms ModuleObjects.Relations.center_relation
#print axioms ModuleObjects.Relations.element_mem
#print axioms ModuleObjects.Relations.trivial_of_image
#print axioms ModuleObjects.Relations.image_iff
#print axioms ModuleObjects.Relations.trivial_of_surjective
#print axioms ModuleObjects.flat_iff_tests
#print axioms ModuleObjects.flat_iff_finite_free
#print axioms ModuleObjects.flat_iff_projective
#print axioms ModuleObjects.surjective_criterion
#print axioms ModuleObjects.flat_iff_surjective
#print axioms ModuleObjects.flat_iff_baseChange
#print axioms ModuleObjects.Relations.torsion_obstruction
#print axioms ModuleObjects.PositiveCharacteristic.hypotheses
#print axioms ModuleObjects.PositiveCharacteristic.obstruction
#print axioms ModuleObjects.PositiveCharacteristic.counterexample
