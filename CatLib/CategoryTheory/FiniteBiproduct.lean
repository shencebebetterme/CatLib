/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:20:50 +08:00
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Additive functors preserve finite biproducts across universes -/

@[expose] public section
namespace CatLib

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false in
/-- A finite family may be indexed in a larger universe than the category of
small finite sets used for the bundled preservation instance. -/
theorem preservesLargeFiniteBiproduct {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive] {J : Type*} [Fintype J]
    (V : J → A) : PreservesBiproduct V F := by
  refine ⟨fun hb => ⟨isBilimitOfTotal _ ?_⟩⟩
  simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
  erw [← F.map_sum, ← F.map_id, IsBilimit.total hb]

end CatLib
