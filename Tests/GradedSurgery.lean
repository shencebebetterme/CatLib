/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:05:40 +08:00
-/
import CatLib.ModularFunctor.PointedRefinement
import CatLib.ModularFunctor.GradedBlowup

/-! # Characteristic degrees and graded surgery scalars -/

open CatLib CatLib.ModularFunctor.GradedSurgery Matrix
open scoped Classical

-- A single odd framing requires the whole component.
example (s : Finset (Fin 1)) :
    IsCharacteristicSublink (1 : Matrix (Fin 1) (Fin 1) ℤ) s ↔ s = Finset.univ := by
  rw [IsCharacteristicSublink, Fin.forall_fin_one, Finset.eq_univ_iff_forall, Fin.forall_fin_one]
  by_cases h : 0 ∈ s <;> simp [Matrix.one_apply, Int.ModEq, h]

-- The zero presentation has all choices of signs.
example (n : ℕ) (s : Finset (Fin n)) :
    IsCharacteristicSublink (0 : Matrix (Fin n) (Fin n) ℤ) s := by
  simp [IsCharacteristicSublink]

-- A singular presentation also permits finite noncyclic coefficient groups.
example (n : ℕ) {G : Type*} [CommGroup G] [Finite G] {c : G} (hc : c * c = 1) :
    Nat.card {y : Fin n → G // IsCharacteristic 0 c y} =
      Nat.card ((Fin n → ℤ) →+ Additive G) := by
  have hp : (0 : Matrix (Fin n) (Fin n) ℤ).Presents (AddMonoidHom.id _) :=
    ⟨Function.surjective_id, fun x => by simp [eq_comm]⟩
  exact card_characteristic isSymm_zero hp hc

#print axioms FusionGrading.characterLift_unique
#print axioms FusionGrading.characterObject_neutral
#print axioms monodromyParity.existsUnique_sign
#print axioms monodromyParity.character_twist
#print axioms FusionGrading.characterTranslate_sMatrix
#print axioms exists_characteristic_sublink
#print axioms card_characteristic
#print axioms gaussSector_support
#print axioms gaussSector_ne_zero
#print axioms graded_blowup
#print axioms pointedSector_zero
#print axioms pointed_decomposition_of_presentation
#print axioms cohomological_decomposition
#print axioms sign_decomposition
