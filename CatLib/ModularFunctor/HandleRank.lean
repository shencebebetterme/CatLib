/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:40:56 +08:00
-/
module

public import CatLib.ModularFunctor.HandleVacuumLine
public import CatLib.ModularFunctor.VacuumTorus

/-! # Rank in positive genus

Inserting a handlebody state gives an embedding of the torus block in
every positive-genus block. Its retraction contracts the inserted handles.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]

/-- The rank of a positive-genus surface block is at least the number of simple labels. -/
theorem card_le_finrank_surfaceObject (g : ℕ) :
    Fintype.card (SimpleClass C) ≤ Module.finrank k (𝟙_ C ⟶ surfaceObject k (g + 1) []) := by
  let H := handleObject (C := C) k
  obtain ⟨r, hr⟩ := handlebodyState_split (C := C) k g
  let i : H ⟶ surfaceObject k (g+1) [] := (ρ_ H).inv ≫ H ◁ handlebodyState k g
  let p : surfaceObject k (g+1) [] ⟶ H := H ◁ r ≫ (ρ_ H).hom
  have hip : i ≫ p = 𝟙 _ := by
    change ((ρ_ H).inv ≫ H ◁ handlebodyState k g) ≫ H ◁ r ≫ (ρ_ H).hom = _
    rw [Category.assoc, ← Category.assoc (H ◁ _), ← whiskerLeft_comp, hr]
    simp
  have hinj : Function.Injective (Linear.rightComp k (𝟙_ C) i) := by
    intro a b hab
    have h : (a ≫ i) ≫ p = (b ≫ i) ≫ p := congrArg (· ≫ p) hab
    simpa [hip] using h
  have he := (vacuumTorusCoordinates (C := C) k).finrank_eq
  rw [Module.finrank_pi] at he
  rw [← he]
  exact LinearMap.finrank_le_finrank_of_injective hinj

end CatLib.ModularFunctor
