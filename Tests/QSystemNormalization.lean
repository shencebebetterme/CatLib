/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:06:59 +08:00
-/
module

import CatLib.TensorCategory.Condensation.QSystemUniqueness
import CatLib.FusionCategory.Unitarity.Condensation
import CatLib.FusionCategory.Frobenius.ConnectedQuotient

/-! # Intrinsic Q-systems and condensation in a unitary fusion category -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.QuantumSchur CatLib.CStarCategory
open CatLib.TensorCategory

universe u v
variable {C : Type u} [Category.{v} C] [UFC C] {A B D : C} [MonObj A]

example (d : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) :
    Simple (RightModules.regular A) ↔
      ∃ e : A ≅ A, letI := MonObj.ofIso e; IsNormalizedQSystem A := by
  rw [normalizable_iff d,Frobenius.simple_regular_iff_separable_connected ℂ A,and_iff_left d]

example [Simple (RightModules.regular A)] :
    ∃! x : A ⟶ A, Positive x ∧ IsIso x ∧ convolution x x = x :=
  existsUnique_idempotent A (Frobenius.separable_of_simple_regular ℂ A)
    (RightModules.connected_of_simple_regular ℂ A)

example (i : A ≅ B) (j : A ≅ D)
    (d : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    (h : letI := MonObj.ofIso i; IsNormalizedQSystem B)
    (g : letI := MonObj.ofIso j; IsNormalizedQSystem D) :
    IsUnitaryIso (i.symm ≪≫ j) ∧ i.hom ≫ dagger i.hom = j.hom ≫ dagger j.hom :=
  ⟨unitary_comparison i j d h g,metric_unique i j d h g⟩

example [MonObj B] (h : IsNormalizedQSystem A) (g : IsNormalizedQSystem B)
    (d : Module.finrank ℂ (𝟙_ C ⟶ B) = 1) (f : A ⟶ B) [IsMonHom f] [Epi f] :
    dagger f ≫ f = 𝟙 B :=
  h.coisometry g d f

example [BraidedCategory C] [IsCommMonObj A] (a : IsConnectedEtaleAlgebraObject ℂ A) :
    ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : UFC E),
      IsTensorEquivalent ℂ E (RightModules A) :=
  unitary_modules A a

#print axioms CatLib.PerronCone.eigenline
#print axioms CatLib.PerronCone.eigenoperator
#print axioms CatLib.QuantumSchur.normalizable_iff
#print axioms CatLib.QuantumSchur.existsUnique_idempotent
#print axioms CatLib.IsNormalizedQSystem.unitary
#print axioms CatLib.QuantumSchur.metric_unique
#print axioms CatLib.QuantumSchur.unitary_modules
