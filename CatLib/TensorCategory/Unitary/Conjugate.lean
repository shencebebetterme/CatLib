/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Conjugating a functor by a family of automorphisms of its values, and when the result is a
unitary monoidal functor.
-/
public import CatLib.TensorCategory.Unitary.TensorCriterion
public import CatLib.CategoryTheory.Dagger.Iso
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
open CatLib
/-!
# Conjugating a functor by automorphisms of its values

Let `F : C ⥤ D` be a functor and `w X : F X ≅ F X` a family of automorphisms of its values,
not necessarily natural.  The conjugated functor `CatLib.TensorCategory.conjFunctor F w` is `F` on objects
and `f ↦ (w X)⁻¹ ≫ F f ≫ w Y` on morphisms; the family `w` is a natural isomorphism from `F`
to it (`CatLib.TensorCategory.conjFunctorIso`), along which a monoidal structure of `F`, braided when that
of `F` is, is transported.

For categories with daggers, whether the conjugated functor commutes with the daggers and has
unitary structure isomorphisms depends only on the endomorphisms `R X = w X ≫ (w X)†`:

* `CatLib.TensorCategory.isDaggerFunctor_conjFunctor`: it commutes with the daggers when
  `F (f†) ≫ R X = R Y ≫ (F f)†` for every `f : X ⟶ Y`;
* `CatLib.TensorCategory.dagger_μ_conjFunctor`: its tensor isomorphisms are unitary when
  `μ ≫ R (X ⊗ Y) ≫ μ† = R X ⊗ R Y`;
* `CatLib.TensorCategory.dagger_ε_of_dagger_μ`: a monoidal functor between unitary monoidal categories that
  commutes with the daggers and has unitary tensor isomorphisms has a unitary unit isomorphism.
-/

universe v₁ u₁ v₂ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory DaggerCategory

section Conj

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The functor `F` conjugated by a family of automorphisms `w X` of its values: `F` on objects
and `f ↦ (w X)⁻¹ ≫ F f ≫ w Y` on morphisms.  The family `w` need not be natural. -/
@[simps]
def conjFunctor (F : C ⥤ D) (w : ∀ X, F.obj X ≅ F.obj X) : C ⥤ D where
  obj := F.obj
  map {X Y} f := (w X).inv ≫ F.map f ≫ (w Y).hom

/-- The family `w` is a natural isomorphism from `F` to the functor conjugated by `w`. -/
@[simps!]
def conjFunctorIso (F : C ⥤ D) (w : ∀ X, F.obj X ≅ F.obj X) : F ≅ conjFunctor F w :=
  NatIso.ofComponents w fun {X Y} f => by
    change F.map f ≫ (w Y).hom = (w X).hom ≫ (w X).inv ≫ F.map f ≫ (w Y).hom
    rw [Iso.hom_inv_id_assoc]

variable [MonoidalCategory C] [MonoidalCategory D]

/-- The monoidal structure of `F` transported to the conjugated functor along `w`. -/
instance conjFunctorMonoidal (F : C ⥤ D) [F.Monoidal] (w : ∀ X, F.obj X ≅ F.obj X) :
    (conjFunctor F w).Monoidal :=
  Functor.Monoidal.transport (conjFunctorIso F w)

/-- The family `w` is a monoidal natural isomorphism from `F` to the conjugated functor. -/
instance isMonoidal_conjFunctorIso (F : C ⥤ D) [F.Monoidal] (w : ∀ X, F.obj X ≅ F.obj X) :
    NatTrans.IsMonoidal (conjFunctorIso F w).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport (conjFunctorIso F w)

/-- The conjugate of a braided functor is braided. -/
instance conjFunctorBraided [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]
    (w : ∀ X, F.obj X ≅ F.obj X) : (conjFunctor F w).Braided :=
  { conjFunctorMonoidal F w, Functor.LaxBraided.ofNatIso (conjFunctorIso F w) with }

end Conj

section Dagger

variable {C : Type u₁} [Category.{v₁} C] [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [DaggerCategory D]

/-- The conjugated functor commutes with the daggers as soon as the endomorphisms
`R X = w X ≫ (w X)†` satisfy `F (f†) ≫ R X = R Y ≫ (F f)†` for every `f : X ⟶ Y`. -/
theorem isDaggerFunctor_conjFunctor (F : C ⥤ D) (w : ∀ X, F.obj X ≅ F.obj X)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (dagger f) ≫ (w X).hom ≫ dagger (w X).hom =
      (w Y).hom ≫ dagger (w Y).hom ≫ dagger (F.map f)) :
    CatLib.Unitary.PreservesDagger (conjFunctor F w) := by
  intro X Y f
  change (w Y).inv ≫ F.map (dagger f) ≫ (w X).hom = dagger ((w X).inv ≫ F.map f ≫ (w Y).hom)
  rw [dagger_comp, dagger_comp, Category.assoc]
  calc (w Y).inv ≫ F.map (dagger f) ≫ (w X).hom
      = (w Y).inv ≫ (F.map (dagger f) ≫ (w X).hom ≫ dagger (w X).hom) ≫ dagger (w X).inv := by
        simp only [Category.assoc]
        rw [dagger_hom_comp_dagger_inv, Category.comp_id]
    _ = dagger (w Y).hom ≫ dagger (F.map f) ≫ dagger (w X).inv := by
        rw [h f]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable [MonoidalCategory C] [MonoidalCategory D] [UnitaryMonoidalCategory D]

omit [DaggerCategory C] in
/-- The tensor isomorphisms of the conjugated functor are unitary as soon as the endomorphisms
`R X = w X ≫ (w X)†` satisfy `μ ≫ R (X ⊗ Y) ≫ μ† = R X ⊗ R Y`. -/
theorem dagger_μ_conjFunctor (F : C ⥤ D) [F.Monoidal] (w : ∀ X, F.obj X ≅ F.obj X)
    (h : ∀ X Y : C, Functor.LaxMonoidal.μ F X Y ≫ ((w (X ⊗ Y)).hom ≫ dagger (w (X ⊗ Y)).hom) ≫
      dagger (Functor.LaxMonoidal.μ F X Y) =
        ((w X).hom ≫ dagger (w X).hom) ⊗ₘ ((w Y).hom ≫ dagger (w Y).hom)) (X Y : C) :
    dagger (Functor.LaxMonoidal.μ (conjFunctor F w) X Y) =
      Functor.OplaxMonoidal.δ (conjFunctor F w) X Y := by
  have key : Functor.LaxMonoidal.μ (conjFunctor F w) X Y ≫
      dagger (Functor.LaxMonoidal.μ (conjFunctor F w) X Y) = 𝟙 _ := by
    change (((w X).inv ⊗ₘ (w Y).inv) ≫ Functor.LaxMonoidal.μ F X Y ≫ (w (X ⊗ Y)).hom) ≫
      dagger (((w X).inv ⊗ₘ (w Y).inv) ≫ Functor.LaxMonoidal.μ F X Y ≫ (w (X ⊗ Y)).hom) =
        𝟙 (F.obj X ⊗ F.obj Y)
    rw [dagger_comp, dagger_comp, UnitaryMonoidalCategory.tensor_dagger]
    calc (((w X).inv ⊗ₘ (w Y).inv) ≫ Functor.LaxMonoidal.μ F X Y ≫ (w (X ⊗ Y)).hom) ≫
          (dagger (w (X ⊗ Y)).hom ≫ dagger (Functor.LaxMonoidal.μ F X Y)) ≫
            (dagger (w X).inv ⊗ₘ dagger (w Y).inv)
        = ((w X).inv ⊗ₘ (w Y).inv) ≫ (Functor.LaxMonoidal.μ F X Y ≫
            ((w (X ⊗ Y)).hom ≫ dagger (w (X ⊗ Y)).hom) ≫ dagger (Functor.LaxMonoidal.μ F X Y)) ≫
              (dagger (w X).inv ⊗ₘ dagger (w Y).inv) := by
          simp only [Category.assoc]
      _ = 𝟙 _ := by
          rw [h X Y, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, dagger_hom_comp_dagger_inv,
            tensorHom_id, id_whiskerRight]
  calc dagger (Functor.LaxMonoidal.μ (conjFunctor F w) X Y)
      = Functor.OplaxMonoidal.δ (conjFunctor F w) X Y ≫
          Functor.LaxMonoidal.μ (conjFunctor F w) X Y ≫
            dagger (Functor.LaxMonoidal.μ (conjFunctor F w) X Y) := by
        rw [Functor.Monoidal.δ_μ_assoc]
    _ = Functor.OplaxMonoidal.δ (conjFunctor F w) X Y := by rw [key, Category.comp_id]

end Dagger

end CatLib.TensorCategory
