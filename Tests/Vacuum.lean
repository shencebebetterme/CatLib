import CatLib.TQFT.Vacuum

/-! # Elementary blocks, with no braiding or modularity required -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor
variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C]
    (H X Y Z : C)

example : Module.finrank k (surfaceBlock H 0 []) = 1 := by
  rw [(sphereZero k H).finrank_eq, Module.finrank_self]

example : surfaceBlock H 0 [X] ≃ₗ[k] (𝟙_ C ⟶ X) := sphereOne k H X

example : surfaceBlock H 0 [Y, (Xᘁ : C)] ≃ₗ[k] (X ⟶ Y) := sphereTwo k H X Y

example : Module.finrank k (surfaceBlock H 0 [X,Y,(Zᘁ : C)]) = fusionMultiplicity k X Y Z :=
  sphereThree_finrank k H X Y Z

example (g : ℕ) : surfaceBlock H g [X,𝟙_ C,Y] ≃ₗ[k] surfaceBlock H g [X,Y] :=
  propagateVacuum k H g [X] [Y]

#print axioms vacuumIso
#print axioms wordLastIso
#print axioms propagateVacuum
#print axioms sphereZero
#print axioms sphereZero_id
#print axioms sphereOne
#print axioms sphereTwo
#print axioms sphereThree
#print axioms sphereThree_finrank
