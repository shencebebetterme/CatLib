/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Dualizable
public import CatLib.TensorCategory.Existence
public import CatLib.CategoryTheory.Semisimple.Exact

@[expose] public section
open CatLib
/-!
# The 2-category of finite semisimple module categories

For a linear monoidal category `A` over a field `k`, the finite semisimple right `A`-module
categories, their linear module functors and the module transformations between these form a
bicategory, written `Mod(A)`.

## Main definitions

* `CategoryTheory.SemisimpleModuleCat k A`: a finite semisimple right `A`-module category.
* `CategoryTheory.SemisimpleModuleCat.bicategory`: the bicategory `Mod(A)`.
-/

universe v u w v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonoidalRightAction Functor.LaxRightLinear

variable (k : Type w) [Field k] (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

set_option linter.checkUnivs false in
/-- A finite semisimple right module category over the linear monoidal category `A`: a
`k`-linear abelian category with finite-dimensional morphism spaces, with only finitely many
simple objects up to isomorphism and with every object a finite direct sum of simple objects,
together with a `k`-bilinear right action of `A`. The source takes `A` multifusion; no datum
or law of the notion uses this, and for multifusion `A` the notion is the source's.

See more: standard textbooks
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: the source's hypothesis that the acting category is multifusion is dropped, no datum or law using it, so `A` is any linear monoidal category; finite means finite abelian, automatic when semisimple. -/
structure SemisimpleModuleCat where
  /-- The underlying category. -/
  carrier : Type u
  /-- The category structure. -/
  [category : Category.{v} carrier]
  /-- The addition of morphisms. -/
  [preadditive : Preadditive carrier]
  /-- The scalar multiplication of morphisms. -/
  [linear : Linear k carrier]
  /-- The right action of `A`. -/
  [action : MonoidalRightAction A carrier]
  /-- The category is finite abelian. -/
  [isFiniteAbelian : CatLib.AdmitsFiniteAbelian k carrier]
  /-- The category is semisimple. -/
  [isSemisimple : CatLib.HasSimpleBiproducts carrier]
  /-- The action is bilinear. -/
  [isLinearRightAction : IsLinearRightAction k A carrier]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

namespace SemisimpleModuleCat

variable (M : SemisimpleModuleCat.{v, u} k A)

/-- The category structure of an object of `Mod(A)`. -/
instance instCategoryCarrier : Category.{v} M.carrier := M.category

/-- The addition of morphisms of an object of `Mod(A)`. -/
instance instPreadditiveCarrier : Preadditive M.carrier := M.preadditive

/-- The scalar multiplication of morphisms of an object of `Mod(A)`. -/
instance instLinearCarrier : Linear k M.carrier := M.linear

/-- The right action on an object of `Mod(A)`. -/
instance instActionCarrier : MonoidalRightAction A M.carrier := M.action

/-- An object of `Mod(A)` is finite abelian. -/
instance : CatLib.AdmitsFiniteAbelian k M.carrier := M.isFiniteAbelian

/-- An object of `Mod(A)` is semisimple. -/
instance : CatLib.HasSimpleBiproducts M.carrier := M.isSemisimple

/-- The action on an object of `Mod(A)` is bilinear. -/
instance : IsLinearRightAction k A M.carrier := M.isLinearRightAction

variable {k A} {L M N P : SemisimpleModuleCat.{v, u} k A}

open MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The identity module functor. -/
abbrev idHom (M : SemisimpleModuleCat.{v, u} k A) :
    RightModuleFunctor k A M.carrier M.carrier :=
  ⟨ModuleFunctor.id Aᴹᵒᵖ M.carrier, isRightExactLinear_id⟩

/-- The composite of two module functors, in diagram order. -/
abbrev compHom (F : RightModuleFunctor k A L.carrier M.carrier)
    (G : RightModuleFunctor k A M.carrier N.carrier) :
    RightModuleFunctor k A L.carrier N.carrier :=
  ⟨F.obj.comp G.obj, F.isRightExactLinear.comp G.isRightExactLinear⟩

/-- Whiskering a module transformation by a module functor applied first. -/
def whiskerLeftHom (F : RightModuleFunctor k A L.carrier M.carrier)
    {G H : RightModuleFunctor k A M.carrier N.carrier} (t : G ⟶ H) :
    compHom F G ⟶ compHom F H :=
  ObjectProperty.homMk (ModuleFunctor.whiskerLeft F.obj t.hom)

/-- Whiskering a module transformation by a module functor applied afterwards. -/
def whiskerRightHom {F G : RightModuleFunctor k A L.carrier M.carrier} (t : F ⟶ G)
    (H : RightModuleFunctor k A M.carrier N.carrier) : compHom F H ⟶ compHom G H :=
  ObjectProperty.homMk (ModuleFunctor.whiskerRight t.hom H.obj)

/-- The associativity of composition of module functors. -/
def assocIso (F : RightModuleFunctor k A L.carrier M.carrier)
    (G : RightModuleFunctor k A M.carrier N.carrier)
    (H : RightModuleFunctor k A N.carrier P.carrier) :
    compHom (compHom F G) H ≅ compHom F (compHom G H) :=
  ObjectProperty.isoMk _ (ModuleFunctor.compAssoc F.obj G.obj H.obj)

/-- The left unit law of composition of module functors. -/
def leftUnitorIso (F : RightModuleFunctor k A L.carrier M.carrier) :
    compHom (idHom L) F ≅ F :=
  ObjectProperty.isoMk _ (ModuleFunctor.idComp F.obj)

/-- The right unit law of composition of module functors. -/
def rightUnitorIso (F : RightModuleFunctor k A L.carrier M.carrier) :
    compHom F (idHom M) ≅ F :=
  ObjectProperty.isoMk _ (ModuleFunctor.compId F.obj)

/-- The underlying transformation of a composite of module transformations. -/
@[simp]
theorem comp_val {F G H : RightModuleFunctor k A L.carrier M.carrier} (s : F ⟶ G) (t : G ⟶ H) :
    (s ≫ t).hom.hom = s.hom.hom ≫ t.hom.hom := rfl

/-- The underlying transformation of an identity module transformation. -/
@[simp]
theorem id_val (F : RightModuleFunctor k A L.carrier M.carrier) :
    (𝟙 F : F ⟶ F).hom.hom = 𝟙 F.functor := rfl

/-- Both unitor maps in the underlying functor category have identity components. -/
theorem unitor_component {D : Type*} [Category* D] {x y : D}
    (f : x ⟶ y) : f = 𝟙 x ≫ f ≫ 𝟙 y := by simp

variable (k A) in
/-- The bicategory `Mod(A)`: objects are the finite semisimple right `A`-module categories,
1-morphisms the linear module functors and 2-morphisms the module transformations, composed as
functors and natural transformations are.

See more: standard textbooks
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: the source's hypothesis that the acting category is multifusion is dropped, no datum or law using it, so `A` is any linear monoidal category; linear functors are right exact, which is automatic between semisimple categories; composition is written in diagram order. -/
instance bicategory : Bicategory (SemisimpleModuleCat.{v, u} k A) where
  Hom M N := RightModuleFunctor k A M.carrier N.carrier
  id M := idHom M
  comp F G := compHom F G
  homCategory M N := inferInstanceAs (Category (RightModuleFunctor k A M.carrier N.carrier))
  whiskerLeft F _ _ t := whiskerLeftHom F t
  whiskerRight t H := whiskerRightHom t H
  associator F G H := assocIso F G H
  leftUnitor F := leftUnitorIso F
  rightUnitor F := rightUnitorIso F

  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η :=
    ModuleFunctor.subcategory_hom_ext fun m => unitor_component (η.hom.hom.app m)
  comp_whiskerLeft f g _ _ η :=
    ModuleFunctor.subcategory_hom_ext fun m =>
      unitor_component (η.hom.hom.app (g.functor.obj (f.functor.obj m)))
  id_whiskerRight f g :=
    ModuleFunctor.subcategory_hom_ext fun m => g.functor.map_id (f.functor.obj m)
  comp_whiskerRight η θ i :=
    ModuleFunctor.subcategory_hom_ext fun m =>
      i.functor.map_comp (η.hom.hom.app m) (θ.hom.hom.app m)
  whiskerRight_id η :=
    ModuleFunctor.subcategory_hom_ext fun m => unitor_component (η.hom.hom.app m)
  whiskerRight_comp η g h :=
    ModuleFunctor.subcategory_hom_ext fun m =>
      unitor_component (h.functor.map (g.functor.map (η.hom.hom.app m)))
  whisker_assoc f _ _ η h :=
    ModuleFunctor.subcategory_hom_ext fun m =>
      unitor_component (h.functor.map (η.hom.hom.app (f.functor.obj m)))
  whisker_exchange η θ :=
    ModuleFunctor.subcategory_hom_ext fun m => (θ.hom.hom.naturality (η.hom.hom.app m)).symm
  pentagon f g h i := by
    apply ModuleFunctor.subcategory_hom_ext
    intro m
    show i.functor.map (𝟙 (h.functor.obj (g.functor.obj (f.functor.obj m)))) ≫ 𝟙 _ ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _
    simp only [Functor.map_id, Category.comp_id]
  triangle f g := by
    apply ModuleFunctor.subcategory_hom_ext
    intro m
    show 𝟙 _ ≫ 𝟙 _ = g.functor.map (𝟙 (f.functor.obj m))
    simp only [Functor.map_id, Category.comp_id]

/-- A linear right module functor is right exact between finite semisimple
modules, so it defines a 1-morphism without extra exactness data. -/
abbrev ofLinear (F : M.carrier ⥤ N.carrier)
    [F.RightLinear A] [F.Additive] [F.Linear k] : M ⟶ N :=
  RightModuleFunctor.ofFunctor F
    ⟨inferInstance, inferInstance, (AdmitsLocallyFinite.exact_of_semisimple k F).2⟩

end SemisimpleModuleCat

end CategoryTheory
