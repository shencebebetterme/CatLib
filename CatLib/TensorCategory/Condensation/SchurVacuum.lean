/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:01:51 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurCut
public import CatLib.TensorCategory.Condensation.SchurTrace

/-! # The vacuum coefficient of the regular action

The tensor of two unit vectors represents the Dirac trace. In
particular no finite-dimensionality of the ambient morphism spaces
is needed for the vector-state argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open UnitaryMonoidalCategory MonoidalPreadditive MonoidalLinear Limits
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
    {A : C} [MonObj A]
local notation "d" => dagger μ[A]
local notation "m" => μ[A]
local notation "u" => cup A

def vacuum (A : C) [MonObj A] : 𝟙_ C ⟶ A ⊗ A :=
  η[A] ≫ (ρ_ A).inv ≫ A ◁ η[A]

omit [Preadditive C] [Linear ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C] in
theorem vacuum_alt : vacuum A = η[A] ≫ (λ_ A).inv ≫ η[A] ▷ A := by
  unfold vacuum
  calc
    _ = (ρ_ (𝟙_ C)).inv ≫ η[A] ▷ (𝟙_ C) ≫ A ◁ η[A] := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [UnitaryMonoidalCategory C] in
theorem vacuum_coact (x : A ⟶ A) : vacuum A ≫ coact x = u ≫ A ◁ x := by
  let f := d ≫ A ◁ x
  calc
    _ = η[A] ⊗≫ (A ◁ η[A] ≫ f ▷ A) ⊗≫ A ◁ m := by
      unfold vacuum coact f
      monoidal
    _ = (η[A] ≫ f) ⊗≫ A ◁ (A ◁ η[A] ≫ m) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [MonObj.mul_one]; unfold cup f; monoidal

theorem vacuum_coefficient (x : A ⟶ A) :
    vacuum A ≫ coact x ≫ dagger (vacuum A) = η[A] ≫ x ≫ dagger η[A] := by
  let := daggerComonObj A
  have c : d ≫ dagger η[A] ▷ A = (λ_ A).inv := ComonObj.counit_comul A
  rw [← assoc,vacuum_coact,vacuum_alt,DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,
    dagger_whiskerRight,show dagger (λ_ A).inv = (λ_ A).hom from (leftUnitor_unitary _).symm]
  calc
    _ = (η[A] ≫ d) ⊗≫ (A ◁ x ≫ dagger η[A] ▷ A) ⊗≫ dagger η[A] := by unfold cup; monoidal
    _ = (η[A] ≫ d ≫ dagger η[A] ▷ A) ⊗≫ x ⊗≫ dagger η[A] := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [c]; monoidal

theorem trace_vacuum (s : ScalarUnit C) (x : A ⟶ A) :
    dirac s A x = scalar s (vacuum A ≫ coact x ≫ dagger (vacuum A)) := by
  rw [vacuum_coefficient]
  rfl

end CatLib.QuantumSchur
