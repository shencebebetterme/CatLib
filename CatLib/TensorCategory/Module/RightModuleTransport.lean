/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:42:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalRightModules

/-! # Transport of internal modules along tensor functors

A lax monoidal functor sends the action `r : M ⊗ A → M` to the composite
`F(M) ⊗ F(A) → F(M ⊗ A) → F(M)`. For a tensor equivalence, this construction
identifies the categories of modules over `A` and `F(A)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonObj Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) {A : C} [MonObj A] {X : C}

section Lax
variable [F.LaxMonoidal]

/-- Apply `F` to a right action `r`, using its tensorator to supply the domain of `F(r)`. -/
def mapAction (r : RightModuleObject A X) : RightModuleObject (F.obj A) (F.obj X) where
  act := Functor.LaxMonoidal.μ F X A ≫ F.map r.act
  unit := by
    change F.obj X ◁ (ε F ≫ F.map η[A]) ≫ Functor.LaxMonoidal.μ F X A ≫ F.map r.act = _
    simp [← F.map_comp, r.unit]
  assoc := by
    change F.obj X ◁ (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]) ≫ Functor.LaxMonoidal.μ F X A ≫ F.map r.act =
      (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ F X A ≫ F.map r.act) ▷ F.obj A ≫ Functor.LaxMonoidal.μ F X A ≫ F.map r.act
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      μ_natural_right_assoc, ← F.map_comp, r.assoc]
    simp [Functor.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc]

/-- The functor `C_A → D_{F(A)}` acts by `F` on underlying module morphisms. -/
def mapAlgebra (A : C) [MonObj A] : RightModules A ⥤ RightModules (F.obj A) where
  obj M := ofAction (mapAction F M.action)
  map {M N} f := ⟨F.map f.f, by
    change F.map f.f ▷ F.obj A ≫ Functor.LaxMonoidal.μ F N.A A ≫ F.map N.a = (Functor.LaxMonoidal.μ F M.A A ≫ F.map M.a) ≫ F.map f.f
    rw [μ_natural_left_assoc, Category.assoc, ← F.map_comp, ← F.map_comp, hom_comm A f]⟩
  map_id M := Monad.Algebra.Hom.ext (F.map_id M.A)
  map_comp f g := Monad.Algebra.Hom.ext (F.map_comp f.f g.f)

end Lax

section Strong
variable [F.Monoidal] (A : C) [MonObj A]
local notation "tensorator" => Functor.LaxMonoidal.μ F

/-- A fully faithful tensor functor induces a fully faithful functor on right modules.
Faithfulness of `F` detects the square defining right linearity. -/
def mapAlgebraFullyFaithful (ff : F.FullyFaithful) : (mapAlgebra F A).FullyFaithful where
  preimage {M N} f := ⟨ff.preimage f.f, by
    apply ff.map_injective
    apply (cancel_epi (Functor.LaxMonoidal.μ F M.A A)).mp
    have w := f.h
    change f.f ▷ F.obj A ≫ Functor.LaxMonoidal.μ F N.A A ≫ F.map N.a = (Functor.LaxMonoidal.μ F M.A A ≫ F.map M.a) ≫ f.f at w
    change _ ≫ F.map (ff.preimage f.f ▷ A ≫ N.a) = _ ≫ F.map (M.a ≫ ff.preimage f.f)
    simpa only [Functor.map_comp, ← μ_natural_left_assoc, ff.map_preimage, Category.assoc] using w⟩
  map_preimage f := Monad.Algebra.Hom.ext (ff.map_preimage f.f)
  preimage_map f := Monad.Algebra.Hom.ext (ff.preimage_map f.f)

/-- Pull a right action on `F(X)` back to `X` through a fully faithful
tensor functor. Its structure map is the preimage of `r ∘ μ_F⁻¹`. -/
def preimageAction (ff : F.FullyFaithful) (r : RightModuleObject (F.obj A) (F.obj X)) :
    RightModuleObject A X := by
  let a := ff.preimage (Functor.OplaxMonoidal.δ F X A ≫ r.act)
  have mapped : tensorator X A ≫ F.map a = r.act := by simp [a]
  refine ⟨a, ?_, ?_⟩
  · apply ff.map_injective
    apply (cancel_epi (tensorator X (𝟙_ C))).mp
    apply (cancel_epi (F.obj X ◁ ε F)).mp
    have w := r.unit
    change F.obj X ◁ (ε F ≫ F.map η[A]) ≫ r.act = _ at w
    rw [← mapped, whiskerLeft_comp, Category.assoc, μ_natural_right_assoc] at w
    simpa only [Functor.map_comp, Category.assoc, right_unitality] using w
  · apply ff.map_injective
    apply (cancel_epi (tensorator X (A ⊗ A))).mp
    apply (cancel_epi (F.obj X ◁ tensorator A A)).mp
    have w := r.assoc
    change F.obj X ◁ (tensorator A A ≫ F.map μ[A]) ≫ r.act =
      (α_ _ _ _).inv ≫ r.act ▷ F.obj A ≫ r.act at w
    rw [← mapped] at w
    simpa only [Functor.map_comp, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      μ_natural_right_assoc, μ_natural_left_assoc, Functor.LaxMonoidal.associativity_inv_assoc] using w

/-- Changing the carrier along `e : Y ≅ X` gives the action
`e⁻¹ ∘ r ∘ (e ⊗ id)` on `Y`. -/
def actionOfIso {Y X' : D} (M : D) [MonObj M] (r : RightModuleObject M X') (e : Y ≅ X') :
    RightModuleObject M Y where
  act := e.hom ▷ M ≫ r.act ≫ e.inv
  unit := by rw [whisker_exchange_assoc, reassoc_of% r.unit, rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  assoc := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc e.inv e.hom, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      whisker_exchange_assoc, reassoc_of% r.assoc, associator_inv_naturality_left_assoc]

/-- A tensor equivalence induces an equivalence `C_A ≌ D_{F(A)}` for
every algebra object, including noncommutative and nonseparable algebras. -/
instance [F.IsEquivalence] : (mapAlgebra F A).IsEquivalence := by
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let full := mapAlgebraFullyFaithful F A ff
  let : (mapAlgebra F A).EssSurj := ⟨fun M => by
    obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F) M.A
    let r := actionOfIso (F.obj A) M.action e
    let P := ofAction (preimageAction F A ff r)
    refine ⟨P, ⟨Monad.Algebra.isoMk e ?_⟩⟩
    change e.hom ▷ F.obj A ≫ M.a = (tensorator X A ≫ F.map (ff.preimage _)) ≫ e.hom
    simp [r, actionOfIso, action, Category.assoc]⟩
  exact ⟨full.faithful, full.full, inferInstance⟩
end Strong
end CatLib.RightModules
