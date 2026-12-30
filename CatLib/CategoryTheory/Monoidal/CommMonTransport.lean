/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:54:34 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # Commutativity of algebra quotients and subalgebras -/

@[expose] public section
namespace CategoryTheory.IsCommMonObj

open MonoidalCategory BraidedCategory MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B]

/-- Commutativity descends along an algebra map whose tensor square is epic. -/
theorem of_epi_tensor (f : A ⟶ B) [IsMonHom f] [Epi (f ⊗ₘ f)] [IsCommMonObj A] :
    IsCommMonObj B := by
  constructor
  apply (cancel_epi (f ⊗ₘ f)).mp
  rw [braiding_naturality_assoc, ← IsMonHom.mul_hom f, ← Category.assoc,
    IsCommMonObj.mul_comm]

/-- Commutativity restricts to subalgebras, without exactness assumptions. -/
theorem of_mono (f : A ⟶ B) [IsMonHom f] [Mono f] [IsCommMonObj B] :
    IsCommMonObj A := by
  constructor
  apply (cancel_mono f).mp
  rw [Category.assoc, IsMonHom.mul_hom f, ← braiding_naturality_assoc, IsCommMonObj.mul_comm]

end CategoryTheory.IsCommMonObj
