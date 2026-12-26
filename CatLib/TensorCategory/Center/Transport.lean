/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
/-! # The Drinfeld centre along a tensor equivalence -/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂

noncomputable section

namespace CatLib.TensorCategory

namespace CenterTransport

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (e : C ≌ D)

/-- The counit of an equivalence at an object, as an isomorphism from the image of the
image of the object. -/
def counitApp (Y : D) : e.functor.obj (e.inverse.obj Y) ≅ Y :=
  e.counitIso.app Y

/-- The unit of an equivalence at an object, as an isomorphism to the image of the image of
the object. -/
def unitApp (X : C) : X ≅ e.inverse.obj (e.functor.obj X) :=
  e.unitIso.app X

/-- The counit is natural. -/
@[reassoc]
theorem counitApp_hom_naturality {Y Y' : D} (f : Y ⟶ Y') :
    e.functor.map (e.inverse.map f) ≫ (counitApp e Y').hom = (counitApp e Y).hom ≫ f :=
  e.counit.naturality f

/-- The inverse of the counit is natural. -/
@[reassoc]
theorem counitApp_inv_naturality {Y Y' : D} (f : Y ⟶ Y') :
    f ≫ (counitApp e Y').inv = (counitApp e Y).inv ≫ e.functor.map (e.inverse.map f) :=
  e.counitInv.naturality f

/-- A triangle identity: the counit at the image of an object is the image of the inverse
of the unit. -/
theorem counitApp_hom_functor (X : C) :
    (counitApp e (e.functor.obj X)).hom = e.functor.map (unitApp e X).inv :=
  e.counit_app_functor X

/-- A triangle identity: the inverse of the counit at the image of an object is the image
of the unit. -/
theorem counitApp_inv_functor (X : C) :
    (counitApp e (e.functor.obj X)).inv = e.functor.map (unitApp e X).hom :=
  e.counitInv_app_functor X

end Equivalence

section Hexagon

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {X : D}
  (b : ∀ U, X ⊗ U ≅ U ⊗ X)
  (hnat : ∀ {U U' : D} (f : U ⟶ U'), X ◁ f ≫ (b U').hom = (b U).hom ≫ f ▷ X)

include hnat in
/-- The hexagon condition of a natural family of isomorphisms `X ⊗ U ≅ U ⊗ X` passes along
an isomorphism of the first of the two objects at which it is taken. -/
theorem hexagon_of_iso_left {V U W : D} (f : V ⟶ U) [IsIso f]
    (h : (b (V ⊗ W)).hom = (α_ X V W).inv ≫ (b V).hom ▷ W ≫ (α_ V X W).hom ≫
      V ◁ (b W).hom ≫ (α_ V W X).inv) :
    (b (U ⊗ W)).hom = (α_ X U W).inv ≫ (b U).hom ▷ W ≫ (α_ U X W).hom ≫
      U ◁ (b W).hom ≫ (α_ U W X).inv := by
  rw [← cancel_epi (X ◁ (f ▷ W)), hnat, h]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hnat,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

include hnat in
/-- The hexagon condition of a natural family of isomorphisms `X ⊗ U ≅ U ⊗ X` passes along
an isomorphism of the second of the two objects at which it is taken. -/
theorem hexagon_of_iso_right {V U W : D} (f : V ⟶ U) [IsIso f]
    (h : (b (W ⊗ V)).hom = (α_ X W V).inv ≫ (b W).hom ▷ V ≫ (α_ W X V).hom ≫
      W ◁ (b V).hom ≫ (α_ W V X).inv) :
    (b (W ⊗ U)).hom = (α_ X W U).inv ≫ (b W).hom ▷ U ≫ (α_ W X U).hom ≫
      W ◁ (b U).hom ≫ (α_ W U X).inv := by
  rw [← cancel_epi (X ◁ (W ◁ f)), hnat, h]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hnat,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle]

end Hexagon

section HalfBraiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The half-braiding of the unit object, that of the unit of the centre. -/
def unitHalfBraiding (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    HalfBraiding (𝟙_ C) :=
  (Center.tensorUnit (C := C)).2

/-- The half-braiding of the unit object is made of the unitors. -/
theorem unitHalfBraiding_β (U : C) : (unitHalfBraiding C).β U = λ_ U ≪≫ (ρ_ U).symm := rfl

/-- The half-braiding of a tensor product of two objects with half-braidings, that of their
tensor product in the centre. -/
def tensorHalfBraiding {X Y : C} (a : HalfBraiding X) (b : HalfBraiding Y) :
    HalfBraiding (X ⊗ Y) :=
  (Center.tensorObj ⟨X, a⟩ ⟨Y, b⟩).2

/-- The half-braiding of a tensor product is the half-braiding of the second factor followed
by that of the first. -/
theorem tensorHalfBraiding_β {X Y : C} (a : HalfBraiding X) (b : HalfBraiding Y) (U : C) :
    (tensorHalfBraiding a b).β U = α_ _ _ _ ≪≫ whiskerLeftIso X (b.β U) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (a.β U) Y ≪≫ α_ _ _ _ := rfl

end HalfBraiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (e : C ≌ D) [e.functor.Monoidal]

/-- The half-braiding of an object `Z` of `C` pushed along a monoidal equivalence `C ≌ D`, at
an object `Y` of `D`: the image of the half-braiding of `Z` at the image of `Y` under the
inverse functor, conjugated by the tensorator and the counit. -/
def pushIso {Z : C} (b : HalfBraiding Z) (Y : D) :
    e.functor.obj Z ⊗ Y ≅ Y ⊗ e.functor.obj Z :=
  whiskerLeftIso (e.functor.obj Z) (counitApp e Y).symm ≪≫
    Functor.Monoidal.μIso e.functor Z (e.inverse.obj Y) ≪≫
    e.functor.mapIso (b.β (e.inverse.obj Y)) ≪≫
    (Functor.Monoidal.μIso e.functor (e.inverse.obj Y) Z).symm ≪≫
    whiskerRightIso (counitApp e Y) (e.functor.obj Z)

/-- The pushed half-braiding as a composite of five morphisms. -/
theorem pushIso_hom {Z : C} (b : HalfBraiding Z) (Y : D) :
    (pushIso e b Y).hom = e.functor.obj Z ◁ (counitApp e Y).inv ≫
      μ e.functor Z (e.inverse.obj Y) ≫ e.functor.map (b.β (e.inverse.obj Y)).hom ≫
      δ e.functor (e.inverse.obj Y) Z ≫ (counitApp e Y).hom ▷ e.functor.obj Z := rfl

/-- The pushed half-braiding is natural. -/
theorem pushIso_naturality {Z : C} (b : HalfBraiding Z) {Y Y' : D} (f : Y ⟶ Y') :
    e.functor.obj Z ◁ f ≫ (pushIso e b Y').hom =
      (pushIso e b Y).hom ≫ f ▷ e.functor.obj Z := by
  simp only [pushIso_hom, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, counitApp_inv_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.map_comp_assoc, b.naturality, Functor.map_comp_assoc,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    counitApp_hom_naturality]

/-- **The pushed half-braiding at the image of an object** is the image of the half-braiding
at that object, conjugated by the tensorator. -/
theorem pushIso_functor_obj {Z : C} (b : HalfBraiding Z) (X : C) :
    (pushIso e b (e.functor.obj X)).hom =
      μ e.functor Z X ≫ e.functor.map (b.β X).hom ≫ δ e.functor X Z := by
  rw [pushIso_hom, counitApp_inv_functor, counitApp_hom_functor,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc, b.naturality,
    Functor.map_comp_assoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
    ← comp_whiskerRight, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id]

/-- The hexagon condition of the pushed half-braiding at the images of two objects. -/
theorem pushIso_monoidal_functor_obj {Z : C} (b : HalfBraiding Z) (X X' : C) :
    (pushIso e b (e.functor.obj X ⊗ e.functor.obj X')).hom =
      (α_ (e.functor.obj Z) (e.functor.obj X) (e.functor.obj X')).inv ≫
        (pushIso e b (e.functor.obj X)).hom ▷ e.functor.obj X' ≫
        (α_ (e.functor.obj X) (e.functor.obj Z) (e.functor.obj X')).hom ≫
        e.functor.obj X ◁ (pushIso e b (e.functor.obj X')).hom ≫
        (α_ (e.functor.obj X) (e.functor.obj X') (e.functor.obj Z)).inv := by
  have h := pushIso_naturality e b (μ e.functor X X')
  rw [← cancel_mono (μ e.functor X X' ▷ e.functor.obj Z), ← h]
  simp only [pushIso_functor_obj, b.monoidal, Functor.map_comp,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.comp_id]

/-- The hexagon condition of the pushed half-braiding. -/
theorem pushIso_monoidal {Z : C} (b : HalfBraiding Z) (Y Y' : D) :
    (pushIso e b (Y ⊗ Y')).hom =
      (α_ (e.functor.obj Z) Y Y').inv ≫ (pushIso e b Y).hom ▷ Y' ≫
        (α_ Y (e.functor.obj Z) Y').hom ≫ Y ◁ (pushIso e b Y').hom ≫
        (α_ Y Y' (e.functor.obj Z)).inv :=
  hexagon_of_iso_right (pushIso e b) (pushIso_naturality e b) (counitApp e Y').hom
    (hexagon_of_iso_left (pushIso e b) (pushIso_naturality e b) (counitApp e Y).hom
      (pushIso_monoidal_functor_obj e b (e.inverse.obj Y) (e.inverse.obj Y')))

/-- The half-braiding of the image of an object `Z` that a monoidal equivalence `C ≌ D`
makes of a half-braiding of `Z`. -/
def pushHalfBraiding {Z : C} (b : HalfBraiding Z) : HalfBraiding (e.functor.obj Z) where
  β := pushIso e b
  monoidal := pushIso_monoidal e b
  naturality := pushIso_naturality e b

/-- The components of the pushed half-braiding. -/
theorem pushHalfBraiding_β {Z : C} (b : HalfBraiding Z) (Y : D) :
    (pushHalfBraiding e b).β Y = pushIso e b Y := rfl

omit [MonoidalCategory C] [e.functor.Monoidal] in
/-- A morphism between two objects of `D` with half-braidings commutes with the
half-braidings as soon as it does so at the objects in the image of an equivalence
`C ≌ D`. -/
theorem comm_of_functor_obj {A B : D} (a : HalfBraiding A) (b : HalfBraiding B) (g : A ⟶ B)
    (h : ∀ V : C, g ▷ e.functor.obj V ≫ (b.β (e.functor.obj V)).hom =
      (a.β (e.functor.obj V)).hom ≫ e.functor.obj V ◁ g) (U : D) :
    g ▷ U ≫ (b.β U).hom = (a.β U).hom ≫ U ◁ g := by
  rw [← cancel_epi (A ◁ (counitApp e U).hom), whisker_exchange_assoc, b.naturality,
    reassoc_of% (h (e.inverse.obj U)), a.naturality_assoc, whisker_exchange]

/-- The image of a morphism that commutes with two half-braidings commutes with the pushed
half-braidings, at the images of the objects of `C`. -/
theorem pushIso_comm {Z W : C} (b : HalfBraiding Z) (c : HalfBraiding W) (f : Z ⟶ W)
    (hf : ∀ U, f ▷ U ≫ (c.β U).hom = (b.β U).hom ≫ U ◁ f) (V : C) :
    e.functor.map f ▷ e.functor.obj V ≫ (pushIso e c (e.functor.obj V)).hom =
      (pushIso e b (e.functor.obj V)).hom ≫ e.functor.obj V ◁ e.functor.map f := by
  rw [pushIso_functor_obj, pushIso_functor_obj, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.map_comp_assoc, hf, Functor.map_comp_assoc,
    ← Functor.OplaxMonoidal.δ_natural_right]
  simp only [Category.assoc]

/-- The unit morphism of the functor commutes with the half-braiding of the unit of `D` and
the pushed half-braiding of the unit of `C`. -/
theorem pushIso_unit_comm (V : C) :
    ε e.functor ▷ e.functor.obj V ≫ (pushIso e (unitHalfBraiding C) (e.functor.obj V)).hom =
      ((unitHalfBraiding D).β (e.functor.obj V)).hom ≫ e.functor.obj V ◁ ε e.functor := by
  simp only [pushIso_functor_obj, unitHalfBraiding_β, Iso.trans_hom, Iso.symm_hom,
    Functor.map_comp, Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.whiskerRight_ε_η_assoc]

/-- The tensorator of the functor commutes with the tensor product of two pushed
half-braidings and the pushed half-braiding of the tensor product. -/
theorem pushIso_tensor_comm {X Y : C} (a : HalfBraiding X) (b : HalfBraiding Y) (V : C) :
    μ e.functor X Y ▷ e.functor.obj V ≫
        (pushIso e (tensorHalfBraiding a b) (e.functor.obj V)).hom =
      ((tensorHalfBraiding (pushHalfBraiding e a) (pushHalfBraiding e b)).β
        (e.functor.obj V)).hom ≫ e.functor.obj V ◁ μ e.functor X Y := by
  simp only [pushIso_functor_obj, tensorHalfBraiding_β, pushHalfBraiding_β, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Functor.map_comp,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.comp_id]

/-- The object of the centre of `D` that a monoidal equivalence `C ≌ D` makes of an object of
the centre of `C`. -/
def pushObj (Z : Center C) : Center D :=
  ⟨e.functor.obj Z.1, pushHalfBraiding e Z.2⟩

/-- The morphism of the centre of `D` that a monoidal equivalence `C ≌ D` makes of a
morphism of the centre of `C`: the image of the underlying morphism. -/
def pushHom {Z W : Center C} (f : Z ⟶ W) : pushObj e Z ⟶ pushObj e W :=
  ⟨e.functor.map f.f, comm_of_functor_obj e (pushObj e Z).2 (pushObj e W).2 _
    (pushIso_comm e Z.2 W.2 f.f f.comm)⟩

/-- The functor between the Drinfeld centres that a monoidal equivalence induces. -/
def centerFunctor : Center C ⥤ Center D where
  obj := pushObj e
  map f := pushHom e f
  map_id _ := Center.ext _ _ (e.functor.map_id _)
  map_comp _ _ := Center.ext _ _ (e.functor.map_comp _ _)

/-- The unit isomorphism of the functor between the centres, over that of the
equivalence. -/
def centerFunctorεIso : 𝟙_ (Center D) ≅ (centerFunctor e).obj (𝟙_ (Center C)) :=
  letI f : 𝟙_ (Center D) ⟶ (centerFunctor e).obj (𝟙_ (Center C)) :=
    ⟨ε e.functor, comm_of_functor_obj e (unitHalfBraiding D)
      (pushHalfBraiding e (unitHalfBraiding C)) (ε e.functor) (pushIso_unit_comm e)⟩
  haveI : IsIso f.f := inferInstanceAs (IsIso (ε e.functor))
  Center.isoMk f

/-- The tensorator of the functor between the centres, over that of the equivalence. -/
def centerFunctorμIso (X Y : Center C) :
    (centerFunctor e).obj X ⊗ (centerFunctor e).obj Y ≅ (centerFunctor e).obj (X ⊗ Y) :=
  letI f : (centerFunctor e).obj X ⊗ (centerFunctor e).obj Y ⟶ (centerFunctor e).obj (X ⊗ Y) :=
    ⟨μ e.functor X.1 Y.1, comm_of_functor_obj e
      (tensorHalfBraiding (pushHalfBraiding e X.2) (pushHalfBraiding e Y.2))
      (pushHalfBraiding e (tensorHalfBraiding X.2 Y.2)) (μ e.functor X.1 Y.1)
      (pushIso_tensor_comm e X.2 Y.2)⟩
  haveI : IsIso f.f := inferInstanceAs (IsIso (μ e.functor X.1 Y.1))
  Center.isoMk f

/-- The functor between the centres is monoidal, with the unit morphism and the tensorator
of the equivalence. -/
instance centerFunctorMonoidal : (centerFunctor e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := centerFunctorεIso e
      μIso := centerFunctorμIso e
      μIso_hom_natural_left := fun f X' =>
        Center.ext _ _ (Functor.LaxMonoidal.μ_natural_left e.functor f.f X'.1)
      μIso_hom_natural_right := fun X' f =>
        Center.ext _ _ (Functor.LaxMonoidal.μ_natural_right e.functor X'.1 f.f)
      associativity := fun X Y Z =>
        Center.ext _ _ (Functor.LaxMonoidal.associativity e.functor X.1 Y.1 Z.1)
      left_unitality := fun X =>
        Center.ext _ _ (Functor.LaxMonoidal.left_unitality e.functor X.1)
      right_unitality := fun X =>
        Center.ext _ _ (Functor.LaxMonoidal.right_unitality e.functor X.1) }

/-- The functor between the centres is braided. -/
instance centerFunctorBraided : (centerFunctor e).Braided where
  braided X Y := Center.ext _ _ (by
    change μ e.functor X.1 Y.1 ≫ e.functor.map (X.2.β Y.1).hom =
      (pushIso e X.2 (e.functor.obj Y.1)).hom ≫ μ e.functor Y.1 X.1
    rw [pushIso_functor_obj, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ,
      Category.comp_id])

end CenterTransport

end CatLib.TensorCategory
