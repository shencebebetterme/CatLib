/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # Recognizing a pointed category from its fusion rules -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped Classical
variable {K : Type*} [Field K] [IsAlgClosed K] {C : Type*} [Category* C] [Abelian C] [Linear K C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory K C] [Fintype (SimpleClass C)]

/-- If every label has a two-sided inverse in the multiplication table, every
simple object is tensor invertible in the category. -/
theorem pointed_of_table_inverses {n : ℕ} (e : Fin n ≃ SimpleClass C) {u : Fin n}
    (hu : e u = fusionUnitClass K) (inv : Fin n → Fin n)
    (right : ∀ i k, categoryTable K e i (inv i) k = if k = u then 1 else 0)
    (left : ∀ i k, categoryTable K e (inv i) i k = if k = u then 1 else 0) :
    IsPointedTensorCategory (C := C) := by
  have iso (i j : Fin n) (m : ∀ k, categoryTable K e i j k = if k = u then 1 else 0) :
      Nonempty ((e i).rep ⊗ (e j).rep ≅ 𝟙_ C) := by
    obtain ⟨s⟩ := iso_of_simple_multiplicities K ((e i).rep ⊗ (e j).rep) (e u) (by
      intro k
      obtain ⟨l, rfl⟩ := e.surjective k
      simpa only [categoryTable, fusionMultiplicity, e.apply_eq_iff_eq] using m l)
    exact ⟨s ≪≫ eqToIso (congrArg SimpleClass.rep hu) ≪≫ fusionUnitClassRepIso K⟩
  intro X _
  let i := e.symm (SimpleClass.of X)
  let t : X ≅ (e i).rep := (SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply _).symm)
  obtain ⟨r⟩ := iso i (inv i) (right i)
  obtain ⟨l⟩ := iso (inv i) i (left i)
  exact ⟨(e (inv i)).rep, ⟨whiskerRightIso t _ ≪≫ r⟩, ⟨whiskerLeftIso _ t ≪≫ l⟩⟩

end CatLib
