/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:02:47 +08:00
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.Modular.MugerNondegeneracy
public import Canon.TensorCat.Functor
public import Canon.TensorCat.Centralizer

/-! # Braided equivalences and the Müger center -/

public section
namespace CatLib.QuantumTopology
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section Braided

variable (k : Type*) [Field k] (C D : Type*) [Category* C] [Category* D] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

theorem braided_iff : TensorCat.IsBraidedEquivalent k C D ↔
    Nonempty (LinearBraidedEquivalence k C D) := by
  constructor
  · rintro ⟨F, b, ⟨a, l, _, _, _⟩, e⟩
    exact ⟨{ equiv := F.asEquivalence, braided := b, additive := a, linear := l }⟩
  · rintro ⟨E⟩
    exact ⟨E.equiv.functor, E.braided, ⟨E.additive, E.linear, inferInstance,
      inferInstance, inferInstance⟩, inferInstance⟩

end Braided

section Comparison
variable {C : Type*} [Category* C] [Abelian C]

theorem trivialMuger_iff [MonoidalCategory C] [BraidedCategory C]
    [MonoidalPreadditive C] :
    TensorCat.HasTrivialMugerCenter C ↔ IsMugerNondegenerate C := by
  constructor
  · intro h
    funext X
    apply propext
    constructor
    · intro hx
      obtain ⟨n,b,⟨hb⟩,⟨e⟩⟩ := h X hx
      exact ⟨n,⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
    · rintro ⟨n,⟨e⟩⟩ Y _
      exact ((Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ C)
        (fun _ => (Centralizes.unit_left Y).symm)).of_mono_right e.hom).symm
  · intro h X hx
    have hx' : IsSumOfTensorUnits X := le_of_eq h X hx
    obtain ⟨n,he⟩ := hx'
    exact ⟨n,biproduct.bicone _,⟨biproduct.isBilimit _⟩,he⟩
end Comparison

theorem mugerCenter_iff {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) : TensorCat.mugerCenter C X ↔ ∀ Y, Centralizes X Y :=
  ⟨fun h Y => h Y trivial, fun h Y _ => h Y⟩

end CatLib.QuantumTopology
