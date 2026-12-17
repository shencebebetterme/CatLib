/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:02:07 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Regular
public import CatLib.TwoCategory.TwoVect.Sums

/-! # Finite direct sums of semisimple module categories

The pointwise action on tuples gives the direct sum of EGNO §7.3.4.
The universal property includes the module natural transformations.
We lift the chosen inclusions of 2-vector spaces by taking mates of
the projection lineators. The unit and the zero composites are then
detected on the same functors used for the underlying tuple category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u t

/-- The action on a dependent product is given pointwise, without a finiteness
assumption on the index type. -/
@[instance_reducible] def tupleAction (C : Type*) [Category* C] [MonoidalCategory C]
    {ι : Type*} (M : ι → Type*) [∀ i, Category* (M i)] [∀ i, MonoidalLeftAction C (M i)] :
    MonoidalLeftAction C (∀ i, M i) where
  actionObj X m i := X ⊙ₗ m i
  actionHomLeft f m i := f ⊵ₗ m i
  actionHomRight X {_ _} f i := X ⊴ₗ f i
  actionHom f g i := f ⊙ₗₘ g i
  actionAssocIso X Y m := Pi.isoMk fun i => αₗ X Y (m i)
  actionUnitIso m := Pi.isoMk fun i => λₗ[C] (m i)
  actionHom_def f g := funext fun i => actionHom_def f (g i)
  actionHomRight_id X m := funext fun i => actionHomRight_id X (m i)
  id_actionHomLeft X m := funext fun i => id_actionHomLeft X (m i)
  actionHom_comp f g p q := funext fun i => actionHom_comp f g (p i) (q i)
  actionAssocIso_hom_naturality f g h := funext fun i =>
    actionAssocIso_hom_naturality f g (h i)
  actionUnitIso_hom_naturality f := funext fun i => actionUnitIso_hom_naturality (C := C) (f i)
  whiskerLeft_actionHomLeft X {_ _} f m := funext fun i => whiskerLeft_actionHomLeft X f (m i)
  whiskerRight_actionHomLeft X f m := funext fun i => whiskerRight_actionHomLeft X f (m i)
  associator_actionHom X Y Z m := funext fun i => associator_actionHom X Y Z (m i)
  leftUnitor_actionHom X m := funext fun i => leftUnitor_actionHom X (m i)
  rightUnitor_actionHom X m := funext fun i => rightUnitor_actionHom X (m i)

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type t} [Category.{u} C]
  [MultifusionCategory k C] {ι : Type} [Finite ι] (D : ι → ModCat.{u,u+1} k C)

/-- The family of underlying 2-vector spaces. -/
abbrev spaces (i : ι) := (D i).toTwoVect

/-- The tuple category with componentwise linear action. -/
def sum : ModCat.{u,u+1} k C := by
  let V := TwoVect.sum (spaces D)
  letI : MonoidalLeftAction C V.carrier := tupleAction C (fun i => (D i).carrier)
  letI (X : C) : (actionLeft V.carrier X).Additive :=
    ⟨fun {_ _ f g} => funext fun i =>
      (actionLeft (D i).carrier X).map_add (f := f i) (g := g i)⟩
  letI (m : V.carrier) : (actionRight C m).Additive := by
    let (i : ι) : (actionRight C (m i)).Additive :=
      Functor.additive_of_preserves_binary_products _
    exact ⟨fun {_ _ f g} => funext fun i =>
      (actionRight C (m i)).map_add (f := f) (g := g)⟩
  letI (X : C) : Projective X :=
    projective_of_semisimple (IsMultifusionCategory.semisimple k) X
  exact {
    toTwoVect := V
    linearAction := {
      additive_left _ := inferInstance
      linear_left X := ⟨fun f r => funext fun i =>
        (actionLeft (D i).carrier X).map_smul r (f i)⟩
      linear_right m := ⟨fun f r => funext fun i => (actionRight C (m i)).map_smul r f⟩
      leftExact_right m := (exact_of_all_projective (actionRight C m)).1
      rightExact_right m := (exact_of_all_projective (actionRight C m)).2 } }

/-- The projection is a strict module functor. -/
def projection (i : ι) : sum D ⟶ D i :=
  ⟨{ toFunctor := (TwoVect.projection (spaces D) i).obj
     linear := {
       μₗ := fun _ _ => 𝟙 _
       δₗ := fun _ _ => 𝟙 _
       μₗ_naturality_left := by intros; rw [Category.comp_id, Category.id_comp]; rfl
       μₗ_naturality_right := by intros; rw [Category.comp_id, Category.id_comp]; rfl
       μₗ_associativity := by
         intros
         rw [actionHomRight_id, Category.comp_id, Category.comp_id, Category.id_comp]
         rfl
       μₗ_unitality := by intros; rw [Category.id_comp]; rfl
       δₗ_naturality_left := by intros; rw [Category.comp_id, Category.id_comp]; rfl
       δₗ_naturality_right := by intros; rw [Category.comp_id, Category.id_comp]; rfl
       δₗ_associativity := by
         intros
         rw [actionHomRight_id, Category.comp_id, Category.comp_id, Category.id_comp]
         rfl
       δₗ_unitality_inv := by intros; rw [Category.comp_id]; rfl
       μₗ_comp_δₗ := by intros; rw [Category.id_comp]; rfl
       δₗ_comp_μₗ := by intros; rw [Category.id_comp]; rfl } },
    (TwoVect.projection (spaces D) i).property⟩

variable {Z : ModCat.{u,u+1} k C}

/-- The tuple of module functors has the tuple of their lineators. -/
def tupleHom (F : ∀ i, Z ⟶ D i) : Z ⟶ sum D :=
  let T := TwoVect.tupleHom (spaces D) (Z := Z.toTwoVect) (fun i => (forget Z (D i)).obj (F i))
  ⟨{ toFunctor := T.obj
     linear := {
       μₗ := fun X m i => μₗ (F i).obj.toFunctor X m
       δₗ := fun X m i => δₗ (F i).obj.toFunctor X m
       μₗ_naturality_left := fun f m => funext fun i => μₗ_naturality_left (F i).obj.toFunctor f m
       μₗ_naturality_right := fun X {_ _} f => funext fun i =>
         μₗ_naturality_right (F i).obj.toFunctor X f
       μₗ_associativity := fun X Y m => funext fun i => μₗ_associativity (F i).obj.toFunctor X Y m
       μₗ_unitality := fun m => funext fun i => μₗ_unitality (C := C) (F i).obj.toFunctor m
       δₗ_naturality_left := fun f m => funext fun i => δₗ_naturality_left (F i).obj.toFunctor f m
       δₗ_naturality_right := fun X {_ _} f => funext fun i =>
         δₗ_naturality_right (F i).obj.toFunctor X f
       δₗ_associativity := fun X Y m => funext fun i => δₗ_associativity (F i).obj.toFunctor X Y m
       δₗ_unitality_inv := fun m => funext fun i => δₗ_unitality_inv (C := C) (F i).obj.toFunctor m
       μₗ_comp_δₗ := fun X m => funext fun i => μₗ_comp_δₗ (F i).obj.toFunctor X m
       δₗ_comp_μₗ := fun X m => funext fun i => δₗ_comp_μₗ (F i).obj.toFunctor X m } },
    T.property⟩

/-- The lineator of a composite with a projection is the projected lineator. -/
theorem projection_lineator (F : Z ⟶ sum D) (i : ι) (X : C) (m : Z) :
    μₗ (F ≫ projection D i).obj.toFunctor X m = (μₗ F.obj.toFunctor X m) i :=
  Category.id_comp _

/-- Each coordinate recovers the original module functor, including its lineator. -/
def tupleProjection (F : ∀ i, Z ⟶ D i) (i : ι) : tupleHom D F ≫ projection D i ≅ F i := by
  let e : (tupleHom D F ≫ projection D i).obj.toFunctor ≅ (F i).obj.toFunctor :=
    Iso.refl (F i).obj.toFunctor
  have h : IsModuleNatTrans C e.hom := by
    intro X m
    change μₗ (tupleHom D F ≫ projection D i).obj.toFunctor X m ≫ 𝟙 _ =
      X ⊴ₗ 𝟙 _ ≫ μₗ (F i).obj.toFunctor X m
    rw [projection_lineator, Category.comp_id, actionHomRight_id, Category.id_comp]
    rfl
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk e h (IsModuleNatTrans.inv e h))

/-- Projecting onto all coordinates represents the product on both levels of cells. -/
def productCone : ProductCone D (sum D) where
  π := projection D
  universal Z := by
    refine {
      faithful := ⟨fun {F G η θ} h => ?_⟩
      full := ⟨fun {F G} η => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
    · apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      apply NatTrans.ext
      funext m i
      exact congrArg (fun t : F ≫ projection D i ⟶ G ≫ projection D i => t.hom.hom.app m)
        (congrFun h i)
    · let a : F.obj.toFunctor ⟶ G.obj.toFunctor :=
        NatTrans.pi' (C := fun i => (D i).carrier) fun i => (η i).hom.hom
      have h : IsModuleNatTrans C a := by
        intro X m
        funext i
        have hi := (η i).hom.comm X m
        change μₗ (F ≫ projection D i).obj.toFunctor X m ≫ _ =
          _ ≫ μₗ (G ≫ projection D i).obj.toFunctor X m at hi
        rw [projection_lineator, projection_lineator] at hi
        exact hi
      exact ⟨ObjectProperty.homMk ⟨a, h⟩, rfl⟩
    · exact ⟨tupleHom D F, ⟨Pi.isoMk (tupleProjection D F)⟩⟩

open ModuleAdjunction

/-- The chosen inclusion on tuples obtains a strong lineator from its adjunction. -/
def inclusionData (i : ι) :
    Σ I : D i ⟶ sum D, RightExactModuleFunctor.AdjunctionData I (projection D i) := by
  let U : (D i).carrier ⥤ (sum D).carrier := (TwoVect.inclusion (spaces D) i).obj
  let a : U ⊣ (projection D i).obj.toFunctor := (TwoVect.inclusionData (spaces D) i).2
  letI : U.LeftLinear C := leftAdjointLinear (C := C) a
  exact ⟨⟨{ toFunctor := U }, (TwoVect.inclusion (spaces D) i).property⟩,
    a, fun X => (mate_iff a X).mp (unit_colineator a X)⟩

/-- The inclusion of a summand as a module functor. -/
def inclusion (i : ι) : D i ⟶ sum D := (inclusionData D i).1

/-- The unit and counit 2-cells are module transformations. -/
def inclusionAdjunction (i : ι) :
    Bicategory.Adjunction (inclusion D i) (projection D i) :=
  adjunction (inclusionData D i).2

/-- Lift the diagonal isomorphism by inverting the module unit. -/
def inclusionProjection (i : ι) : inclusion D i ≫ projection D i ≅ 𝟙 (D i) := by
  letI := TwoVect.inclusion_unit_isIso (spaces D) i
  let e : (inclusion D i ≫ projection D i).obj.toFunctor ≅ (ModuleFunctor.id C (D i)).toFunctor :=
    (asIso (TwoVect.inclusionData (spaces D) i).2.unit).symm
  have h : IsModuleNatTrans C e.inv := (inclusionAdjunction D i).unit.hom.comm
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk e (IsModuleNatTrans.inv e.symm h) h)

/-- The forgetful functor detects vanishing of the off-diagonal composites. -/
theorem offDiagonal (i j : ι) (h : i ≠ j) : IsZero (inclusion D i ≫ projection D j) := by
  rw [IsZero.iff_id_eq_zero]
  apply (forget (D i) (D j)).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact (TwoVect.offDiagonal (spaces D) i j h).eq_of_src _ _

/-- The coordinate product and the coproduct from its left adjoints
form a direct sum in the bicategory of module categories. -/
def directSum : DirectSum D (sum D) where
  toProductCone := productCone D
  ι₀ := inclusion D
  couniversal :=
    (productCone D).couniversal_of_adjoints (j := inclusion D) (inclusionAdjunction D)
  diagonal := inclusionProjection D
  offDiagonal := offDiagonal D

/-- All finite sums exist, including the empty tuple. -/
theorem hasFiniteSums : HasFiniteSums (ModCat.{u,u+1} k C) :=
  fun _ E => ⟨sum E, ⟨directSum E⟩⟩

end CatLib.TwoCategory.ModCat
