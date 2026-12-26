/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.TensorCategory.ThickMonoidal

@[expose] public section
/-!
# Centralizers are fusion subcategories

In a braided monoidal category whose tensor product is additive, the centralizer of any
class of objects contains the unit object and is closed under tensor products, direct sums
and retracts, so it is a fusion subcategory. The Müger centre is the centralizer of the
class of all objects.
-/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- The centralizer of a class of objects of a braided monoidal preadditive category is a
fusion subcategory. -/
instance isThickMonoidal_centralizer (P : ObjectProperty C) :
    IsThickMonoidal (braidedCentralizer P) where
  prop_unit := centralizer_unit P
  prop_tensor _ _ h₁ h₂ := centralizer_tensor h₁ h₂
  of_retract r h := centralizer_of_retract r h
  prop_biprod b hb hX hY := by
    have h := centralizer_of_isBilimit (P := P) (b.toBiconeIsBilimit.symm hb)
      (fun j => by rcases j with _ | _ <;> assumption)
    exact h

/-- The Müger centre of a braided monoidal preadditive category is a fusion subcategory. -/
instance isThickMonoidal_mugerCenter : IsThickMonoidal (mugerCenter C) :=
  isThickMonoidal_centralizer ⊤

end CatLib.TensorCategory
