/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:02:47 +08:00
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.Centralizer

/-! # Braided equivalences and the Müger center -/

public section
namespace CatLib.QuantumTopology
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section Comparison
variable {C : Type*} [Category* C] [Abelian C]

theorem trivialMuger_iff [MonoidalCategory C] [BraidedCategory C]
    [MonoidalPreadditive C] :
    CatLib.TensorCategory.HasTrivialMugerCenter C ↔ IsMugerNondegenerate C := by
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
    (X : C) : CatLib.TensorCategory.mugerCenter C X ↔ ∀ Y, Centralizes X Y :=
  ⟨fun h Y => h Y trivial, fun h Y _ => h Y⟩

end CatLib.QuantumTopology
