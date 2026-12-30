/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:02:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.Tuple
public import CatLib.TwoCategory.Modules.Pi
public import CatLib.TwoCategory.Modules.Adjoints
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

variable {k : Type u} [Field k] {C : Type t} [Category.{u} C]
  [Abelian C] [Linear k C] [MonoidalCategory C]
  {ι : Type} [Finite ι] (D : ι → ModCat.{u,u+1} k C)

/-- The family of underlying 2-vector spaces. -/
abbrev spaces (i : ι) := (D i).toTwoVect

/-- The tuple category with componentwise linear action. -/
def sum : ModCat.{u,u+1} k C := ModCat.pi D

/-- The projection is a strict module functor. -/
def projection (i : ι) : sum D ⟶ D i :=
  homOf (ModuleFunctor.eval C (fun j => (D j).carrier) i)

variable {Z : ModCat.{u,u+1} k C}

/-- The tuple of module functors has the tuple of their lineators. -/
def tupleHom (F : ∀ i, Z ⟶ D i) : Z ⟶ sum D :=
  homOf (ModuleFunctor.pi' (M := fun i => (D i).carrier) fun i => (F i).obj)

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

variable [RigidCategory C]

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

variable [EnoughProjectives C]

/-- The coordinate product and the coproduct from its left adjoints
form a direct sum in the bicategory of module categories. -/
def directSum : DirectSum D (sum D) :=
  (productCone D).directSumOfAdjoints (inclusionAdjunction D)
    (inclusionProjection D) (offDiagonal D)

/-- All finite sums exist, including the empty tuple. -/
theorem hasFiniteSums : HasFiniteSums (ModCat.{u,u+1} k C) :=
  fun _ E => ⟨sum E, ⟨directSum E⟩⟩

end CatLib.TwoCategory.ModCat
