/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:54:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalRightModules

/-! # Restriction and lax monoidal images of right modules

Restriction along `u : A ⟶ B` acts by `ρ ∘ (1 ⊗ u)`. A lax monoidal
functor sends a right action to `F(ρ) ∘ μ_{M,B}`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {A B : C} [MonObj A] [MonObj B] (u : A ⟶ B) [IsMonHom u]

/-- Restriction of scalars sends `(M,ρ)` to the action `ρ ∘ (1 ⊗ u)`. -/
def restrictScalars : RightModules B ⥤ RightModules A where
  obj M := ofAction {
    act := M.A ◁ u ≫ M.a
    unit := by rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom]; exact M.action.unit
    assoc := by
      rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, whiskerLeft_comp, Category.assoc]
      erw [M.action.assoc]
      simp only [tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc]
      erw [whisker_exchange_assoc M.a u]
      rfl }
  map {M N} f := {
    f := f.f
    h := by
      change f.f ▷ A ≫ N.A ◁ u ≫ N.a = (M.A ◁ u ≫ M.a) ≫ f.f
      erw [← whisker_exchange_assoc, Category.assoc, hom_comm B f] }

section Lax
variable {D : Type*} [Category* D] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] (R : Mon C)


/-- The lax monoidal image of a module is a module over the image algebra,
with action `FM ⊗ F(R) ⟶ F(M ⊗ R) ⟶ FM`. -/
def laxImage : RightModules R.X ⥤ RightModules (F.mapMon.obj R).X where
  obj M := ofAction {
    act := Functor.LaxMonoidal.μ F M.A R.X ≫ F.map M.a
    unit := by
      change F.obj M.A ◁ (Functor.LaxMonoidal.ε F ≫ F.map η[R.X]) ≫ _ = _
      erw [whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp,
        M.action.unit, Functor.LaxMonoidal.right_unitality]
    assoc := by
      change F.obj M.A ◁ (Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X]) ≫ _ = _
      erw [whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp,
        M.action.assoc, Functor.map_comp, Functor.map_comp, Functor.LaxMonoidal.associativity_inv_assoc,
        ← Functor.LaxMonoidal.μ_natural_left_assoc, comp_whiskerRight]
      simp only [Category.assoc]; rfl }
  map {M N} f := ⟨F.map f.f, by
    change F.map f.f ▷ F.obj R.X ≫ Functor.LaxMonoidal.μ F N.A R.X ≫ F.map N.a = _ ≫ F.map f.f
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp, hom_comm R.X f, Functor.map_comp]
    exact (Category.assoc ..).symm⟩
  map_id _ := Monad.Algebra.Hom.ext (F.map_id _)
  map_comp f g := Monad.Algebra.Hom.ext (F.map_comp f.f g.f)
end Lax
end CatLib.RightModules
