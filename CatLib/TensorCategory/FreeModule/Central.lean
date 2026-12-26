/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.KaroubiCenter
public import CatLib.TensorCategory.FreeModule.Fusion
public import CatLib.TensorCategory.Centralizer
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
/-! # The central structure of the free module functor -/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v₁ v u₁ u

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

namespace FreeMod

omit [IsCommMonObj A] in
/-- The braiding `β_ X W` of `C` is natural in `W` for all morphisms of free modules. -/
theorem whiskerLeft_comp_inc_braiding (X : C) {W W' : FreeMod A} (g : W ⟶ W') :
    (of X : FreeMod A) ◁ g ≫ inc (β_ X W'.obj).hom =
      (inc (β_ X W.obj).hom : (of X : FreeMod A) ⊗ W ⟶ W ⊗ of X) ≫ g ▷ (of X : FreeMod A) := by
  ext
  simp only [comp_inc_hom, inc_comp_hom, whiskerLeft_hom, whiskerRight_hom, slide,
    tensorObj_obj, Category.assoc]
  rw [← BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The half-braiding of the free module on `X` given by the braidings `β_ X W` of `C`. -/
def halfBraiding (X : C) : HalfBraiding (of X : FreeMod A) where
  β W := incIso (β_ X W.obj)
  monoidal U U' := by
    simp only [incIso_hom, associator_eq, incIso_inv, inc_whiskerRight, whiskerLeft_inc,
      ← inc_comp]
    exact congrArg _ (BraidedCategory.braiding_tensor_right_hom X U.obj U'.obj)
  naturality f := whiskerLeft_comp_inc_braiding X f

/-! ### The two lifts of the free module functor to the centre of the free modules -/

/-- The half-braidings of the free modules are natural in the generating object. -/
@[simp] theorem halfBraiding_β_hom (X : C) (W : FreeMod A) :
    ((halfBraiding X).β W).hom = (inc (β_ X W.obj).hom : (of X : FreeMod A) ⊗ W ⟶ W ⊗ of X) :=
  rfl

theorem halfBraiding_map {X Y : C} (f : X ⟶ Y) (U : FreeMod A) :
    (free A).map f ▷ U ≫ ((halfBraiding Y).β U).hom =
      ((halfBraiding X).β U).hom ≫ U ◁ (free A).map f := by
  change (inc f : (of X : FreeMod A) ⟶ of Y) ▷ U ≫ inc (β_ Y U.obj).hom =
    inc (β_ X U.obj).hom ≫ U ◁ (inc f : (of X : FreeMod A) ⟶ of Y)
  rw [inc_whiskerRight, whiskerLeft_inc, ← inc_comp, ← inc_comp]
  exact congrArg _ (BraidedCategory.braiding_naturality_left f U.obj)

variable (A) in
/-- The lift of the free module functor to the Drinfeld centre of the category of free
modules: the free module on `X` with the half-braiding given by the braidings `β_ X W`. -/
def centerFunctor : C ⥤ Center (FreeMod A) :=
  Center.liftFunctor (free A) (fun X => halfBraiding X) halfBraiding_map

/-- The half-braiding of the free module on the unit of `C` is the half-braiding of the unit of the
centre, along the unit morphism of the free module functor. -/
theorem halfBraiding_ε (U : FreeMod A) :
    Functor.LaxMonoidal.ε (free A) ▷ U ≫ ((halfBraiding (𝟙_ C)).β U).hom =
      ((𝟙_ (Center (FreeMod A))).2.β U).hom ≫ U ◁ Functor.LaxMonoidal.ε (free A) := by
  change 𝟙 (𝟙_ (FreeMod A)) ▷ U ≫ inc (β_ (𝟙_ C) U.obj).hom =
    ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ 𝟙 (𝟙_ (FreeMod A))
  erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]
  rw [leftUnitor_eq, rightUnitor_eq, incIso_hom, incIso_inv, ← inc_comp]
  exact congrArg _ (braiding_tensorUnit_left U.obj)

/-- The half-braiding of the free module on a tensor product `X ⊗ Y` is the half-braiding of the
tensor product in the centre, along the tensor morphism of the free module functor. -/
theorem halfBraiding_μ (X Y : C) (U : FreeMod A) :
    Functor.LaxMonoidal.μ (free A) X Y ▷ U ≫ ((halfBraiding (X ⊗ Y)).β U).hom =
      ((α_ ((free A).obj X) ((free A).obj Y) U).hom ≫
        (free A).obj X ◁ ((halfBraiding Y).β U).hom ≫
          (α_ ((free A).obj X) U ((free A).obj Y)).inv ≫
            ((halfBraiding X).β U).hom ▷ (free A).obj Y ≫
              (α_ U ((free A).obj X) ((free A).obj Y)).hom) ≫
        U ◁ Functor.LaxMonoidal.μ (free A) X Y := by
  change 𝟙 (of X ⊗ of Y : FreeMod A) ▷ U ≫ inc (β_ (X ⊗ Y) U.obj).hom =
    (inc (α_ X Y U.obj).hom ≫ (of X : FreeMod A) ◁ (inc (β_ Y U.obj).hom : of Y ⊗ U ⟶ U ⊗ of Y) ≫
      inc (α_ X U.obj Y).inv ≫ (inc (β_ X U.obj).hom : (of X : FreeMod A) ⊗ U ⟶ U ⊗ of X) ▷ of Y ≫
        inc (α_ U.obj X Y).hom) ≫ U ◁ 𝟙 (of X ⊗ of Y : FreeMod A)
  erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]
  rw [whiskerLeft_inc, inc_whiskerRight, ← inc_comp, ← inc_comp, ← inc_comp, ← inc_comp]
  exact congrArg _ (BraidedCategory.braiding_tensor_left_hom X Y U.obj)

/-- The lift of the free module functor to the centre of the free modules is monoidal, with
identity structure morphisms. -/
noncomputable instance centerFunctorMonoidal : (centerFunctor A).Monoidal :=
  Center.liftFunctorMonoidal (free A) (fun X => halfBraiding X) halfBraiding_map halfBraiding_ε
    halfBraiding_μ

/-- The lift of the free module functor to the centre of the free modules is braided. -/
noncomputable instance centerFunctorBraided : (centerFunctor A).Braided :=
  Center.liftFunctorBraided (free A) (fun X => halfBraiding X) halfBraiding_map halfBraiding_ε
    halfBraiding_μ (fun X Y => by
    change 𝟙 (of X ⊗ of Y : FreeMod A) ≫ inc (β_ X Y).hom =
      inc (β_ X Y).hom ≫ 𝟙 (of Y ⊗ of X : FreeMod A)
    erw [Category.id_comp, Category.comp_id])

/-! ### The second lift, along a functor whose values centralize `A` -/

end FreeMod

namespace ProjMod

/-! ### The central functor to the centre of the retracts of free modules -/

variable (A) in
/-- The central functor of a commutative algebra `A` of a braided monoidal category `C`: the
free module on `X`, in the Drinfeld centre of the category of retracts of free `A`-modules,
with the half-braiding given by the braidings `β_ X W` of `C`, cut down by the idempotents. -/
noncomputable def central : C ⥤ DrinfeldCenter (ProjMod A) :=
  FreeMod.centerFunctor A ⋙ Karoubi.centerFunctor (FreeMod A)

/-- The central functor is monoidal, with identity structure morphisms. -/
noncomputable instance centralMonoidal : (central A).Monoidal :=
  inferInstanceAs (FreeMod.centerFunctor A ⋙ Karoubi.centerFunctor (FreeMod A)).Monoidal

/-- The central functor is braided. -/
noncomputable instance centralBraided : (central A).Braided :=
  inferInstanceAs (FreeMod.centerFunctor A ⋙ Karoubi.centerFunctor (FreeMod A)).Braided

/-- The inverse of the half-braiding of the image of `X` under the central functor. -/
theorem halfBraiding_central_inv_f (X : C) (U : ProjMod A) :
    (DrinfeldCenter.halfBraiding ((central A).obj X) U).inv.f =
      U.p ▷ (FreeMod.of X : FreeMod A) ≫ FreeMod.inc (β_ X U.X.obj).inv := rfl

/-! ### Additivity, linearity and faithfulness -/

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The central functor is additive. -/
instance central_additive : (central A).Additive where
  map_add {X Y f g} := DrinfeldCenter.hom_ext (by
    change (free A).map (f + g) = (free A).map f + (free A).map g
    exact Functor.map_add _)

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The central functor is linear. -/
instance central_linear : (central A).Linear k where
  map_smul {X Y} f c := DrinfeldCenter.hom_ext (by
    change (free A).map (c • f) = c • (free A).map f
    exact Functor.map_smul _ _ _)

end Linear

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The free module functor is faithful when the unit of `A` has a retraction. -/
theorem free_faithful {e : A ⟶ 𝟙_ C} (he : η[A] ≫ e = 𝟙 (𝟙_ C)) : (free A).Faithful where
  map_injective {X Y f g} hfg := by
    have h1 : (FreeMod.inc f : (FreeMod.of X : FreeMod A) ⟶ FreeMod.of Y).hom =
        (FreeMod.inc g : (FreeMod.of X : FreeMod A) ⟶ FreeMod.of Y).hom :=
      congrArg (fun φ : (free A).obj X ⟶ (free A).obj Y => φ.f.hom) hfg
    have h2 : ∀ a : X ⟶ Y, (a ≫ FreeMod.unit A Y) ≫ Y ◁ e ≫ (ρ_ Y).hom = a := fun a => by
      rw [FreeMod.unit, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        he, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    rw [← h2 f, ← h2 g]
    exact congrArg (· ≫ Y ◁ e ≫ (ρ_ Y).hom) h1

/-- The central functor is faithful when the unit of `A` has a retraction. -/
theorem central_faithful {e : A ⟶ 𝟙_ C} (he : η[A] ≫ e = 𝟙 (𝟙_ C)) : (central A).Faithful :=
  haveI := free_faithful he
  ⟨fun {_ _ _ _} hfg => (free A).map_injective
    (congrArg (DrinfeldCenter.forget (ProjMod A)).map hfg)⟩

end ProjMod

end CatLib.TensorCategory
