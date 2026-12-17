/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Group actions on categories and equivariantization

A left action of `Discrete G` uses Mathlib's action associator and unit. Its structure
isomorphism identifies `T (g * h)` with the composite that first applies `T h`, then `T g`.
The reverse isomorphism is EGNO's γ in §2.7. -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory
open MonoidalLeftAction

universe w v u

/-- A coherent left action of a group on a category (§2.7.1(i)). -/
abbrev CategoricalGroupAction (G : Type w) [Group G] (C : Type u) [Category.{v} C] :=
  MonoidalLeftAction (Discrete G) C

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [CategoricalGroupAction G C]

namespace CategoricalGroupAction

/-- The endofunctor `T g` of the underlying category. -/
abbrev act (C : Type u) [Category.{v} C] [CategoricalGroupAction G C] (g : G) : C ⥤ C :=
  actionLeft C (Discrete.mk g)

/-- The natural isomorphism γ identifies `T g ∘ T h` with `T (g * h)`. -/
def mulIso (C : Type u) [Category.{v} C] [CategoricalGroupAction G C] (g h : G) :
    act C h ⋙ act C g ≅ act C (g * h) :=
  (((actionAssocNatIso (Discrete G) C).app (Discrete.mk g)).app (Discrete.mk h)).symm

/-- The coherent unit comparison `T 1 ≅ 𝟭 C`. -/
abbrev oneIso (G : Type w) [Group G] (C : Type u) [Category.{v} C] [CategoricalGroupAction G C] :
    act C (1 : G) ≅ 𝟭 C := actionUnitNatIso (Discrete G) C

/-- The inverse group element supplies the inverse to the action of `g`. -/
def equivalence (C : Type u) [Category.{v} C] [CategoricalGroupAction G C] (g : G) : C ≌ C :=
  CategoryTheory.Equivalence.mk (act C g) (act C g⁻¹)
    ((mulIso C g⁻¹ g ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ oneIso G C).symm)
    (mulIso C g g⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ oneIso G C)

instance (g : G) : (act C g).IsEquivalence := (equivalence C g).isEquivalence_functor

end CategoricalGroupAction

open CategoricalGroupAction

/-- An object of the equivariantization `Cᴳ` (§2.7.2). The square compares applying `T g` to
`u h` and then `u g` with multiplying the two group elements first. -/
structure EquivariantObject (G : Type w) [Group G] (C : Type u) [Category.{v} C]
    [CategoricalGroupAction G C] where
  /-- The underlying object of `C`. -/
  obj : C
  /-- The chosen action isomorphisms `T g X ≅ X`. -/
  u (g : G) : (act C g).obj obj ≅ obj
  /-- The equivariance square for multiplication in `G`. -/
  mul (g h : G) : (act C g).map (u h).hom ≫ (u g).hom =
    (mulIso C g h).hom.app obj ≫ (u (g * h)).hom

namespace EquivariantObject

/-- A morphism of equivariant objects is an intertwiner for every element of the group. -/
@[ext] structure Hom (X Y : EquivariantObject G C) where
  /-- The arrow in the original category. -/
  hom : X.obj ⟶ Y.obj
  /-- The arrow intertwines the isomorphisms of `X` and `Y`. -/
  comm (g : G) : (X.u g).hom ≫ hom = (act C g).map hom ≫ (Y.u g).hom

attribute [reassoc] Hom.comm

instance : Category (EquivariantObject G C) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun g ↦ by rw [(act C g).map_id, Category.id_comp, Category.comp_id]⟩
  comp f p := ⟨f.hom ≫ p.hom, fun g ↦ by simp only [Functor.map_comp, f.comm_assoc, p.comm, Category.assoc]⟩

@[simp] theorem id_hom (X : EquivariantObject G C) : (𝟙 X : Hom X X).hom = 𝟙 X.obj := rfl

@[simp] theorem comp_hom {X Y Z : EquivariantObject G C} (f : X ⟶ Y) (p : Y ⟶ Z) :
    (f ≫ p).hom = f.hom ≫ p.hom := rfl

/-- EGNO's forgetful functor (2.37). -/
@[simps] def forget (G : Type w) [Group G] (C : Type u) [Category.{v} C]
    [CategoricalGroupAction G C] : EquivariantObject G C ⥤ C where
  obj X := X.obj
  map f := f.hom

instance : (forget G C).Faithful where
  map_injective := fun h ↦ Hom.ext h

end EquivariantObject

set_option warn.classDefReducibility false in
/-- An action on a monoidal category (§2.7.1(ii)) equips the *given* action functors
with strong monoidal structures and makes the group multiplication and unit comparisons
monoidal natural transformations. -/
class MonoidalGroupAction (G : Type w) [Group G] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [CategoricalGroupAction G C] where
  /-- The strong monoidal structure on each group element's autoequivalence. -/
  [monoidal (g : G) : (act C g).Monoidal]
  /-- The comparison between successive actions and their product is monoidal. -/
  [mul_monoidal (g h : G) : (mulIso C g h).hom.IsMonoidal]
  /-- The comparison of the identity element's action with the identity functor is monoidal. -/
  [one_monoidal : (oneIso G C).hom.IsMonoidal]

attribute [instance_reducible] MonoidalGroupAction.monoidal
attribute [instance] MonoidalGroupAction.monoidal MonoidalGroupAction.mul_monoidal
  MonoidalGroupAction.one_monoidal

/-- An action by tensor autoequivalences (§4.15.1) is a monoidal action with `k`-linear
action functors. Equivalences preserve all existing limits and colimits. -/
class TensorGroupAction (k : Type*) [Field k] (G : Type w) [Group G] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [CategoricalGroupAction G C] extends MonoidalGroupAction G C where
  /-- Each `T g` respects the scalar action on each Hom space. -/
  [linear (g : G) : (act C g).Linear k]

attribute [instance] TensorGroupAction.linear

/-- The monoidal structure of each `T g` preserves the braiding (§8.23.6). -/
class IsBraidedGroupAction (G : Type w) [Group G] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [CategoricalGroupAction G C]
    [MonoidalGroupAction G C] : Prop where
  /-- The tensor comparison of the given action intertwines the two braidings. -/
  braided (g : G) (X Y : C) : Functor.LaxMonoidal.μ (act C g) X Y ≫ (act C g).map (β_ X Y).hom =
    (β_ ((act C g).obj X) ((act C g).obj Y)).hom ≫ Functor.LaxMonoidal.μ (act C g) Y X

/-- The existing strong monoidal structure of each action functor upgrades to a braided functor. -/
@[instance_reducible] def IsBraidedGroupAction.braidedFunctor [MonoidalCategory C] [BraidedCategory C]
    [MonoidalGroupAction G C] [IsBraidedGroupAction G C] (g : G) : (act C g).Braided where
  braided := IsBraidedGroupAction.braided g

section EquivariantTensor

set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace EquivariantObject

/-- Lift an isomorphism that intertwines all action maps. -/
@[simps] def isoMk {X Y : EquivariantObject G C} (f : X.obj ≅ Y.obj)
    (hf : ∀ g, (X.u g).hom ≫ f.hom = (act C g).map f.hom ≫ (Y.u g).hom) : X ≅ Y where
  hom := ⟨f.hom, hf⟩
  inv := ⟨f.inv, fun g ↦ by
    apply (cancel_epi ((act C g).map f.hom)).1
    rw [← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, (act C g).map_id, Category.id_comp]⟩
  hom_inv_id := Hom.ext f.hom_inv_id
  inv_hom_id := Hom.ext f.inv_hom_id

variable [MonoidalCategory C] [MonoidalGroupAction G C]

private theorem monoidal_app_δ {F H : C ⥤ C} [F.Monoidal] [H.Monoidal] (a : F ⟶ H)
    [a.IsMonoidal] (X Y : C) : a.app (X ⊗ Y) ≫ δ H X Y = δ F X Y ≫ (a.app X ⊗ₘ a.app Y) := by
  apply (cancel_epi (μ F X Y)).1
  rw [← Category.assoc, NatTrans.IsMonoidal.tensor, Category.assoc, μ_δ, Category.comp_id,
    μ_δ_assoc]

/-- The equivariant structure on the tensor product first applies the inverse tensor
comparison for `T g` and then the two equivariant isomorphisms. -/
def tensorObj (X Y : EquivariantObject G C) : EquivariantObject G C where
  obj := X.obj ⊗ Y.obj
  u g := (μIso (act C g) X.obj Y.obj).symm ≪≫ (X.u g ⊗ᵢ Y.u g)
  mul g h := by
    let F := act C g
    let H := act C h
    let a := (mulIso C g h).hom
    change F.map (δ H _ _ ≫ _) ≫ δ F _ _ ≫ _ = a.app _ ≫ δ _ _ _ ≫ _
    simp only [tensorIso_hom]
    rw [CategoryTheory.Functor.map_comp, Category.assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom, X.mul, Y.mul,
      ← tensorHom_comp_tensorHom, ← Category.assoc (a.app _), monoidal_app_δ, Category.assoc]
    rw [comp_δ, Category.assoc]

/-- The monoidal unit with the unit isomorphisms supplied by the action functors. -/
def tensorUnit (G : Type w) [Group G] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C] : EquivariantObject G C where
  obj := 𝟙_ C
  u g := (εIso (act C g)).symm
  mul g h := by
    change η (act C h ⋙ act C g) = (mulIso C g h).hom.app _ ≫ η _
    apply (cancel_epi (ε (act C h ⋙ act C g))).1
    rw [ε_η, ← Category.assoc, NatTrans.IsMonoidal.unit, ε_η]

/-- Tensor two intertwiners using their underlying arrows in `C`. -/
def tensorMap {X X' Y Y' : EquivariantObject G C} (f : X ⟶ X') (p : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' where
  hom := f.hom ⊗ₘ p.hom
  comm g := by
    change (δ (act C g) _ _ ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) ≫ _ =
      _ ≫ δ (act C g) _ _ ≫ _
    rw [Category.assoc, tensorHom_comp_tensorHom, f.comm, p.comm,
      ← tensorHom_comp_tensorHom, ← Category.assoc, δ_natural, Category.assoc]
    rfl

/-- The associator of the underlying category intertwines the equivariant structures. -/
def associatorIso (X Y Z : EquivariantObject G C) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoMk (α_ X.obj Y.obj Z.obj) fun g ↦ by
    let F := act C g
    change (δ F _ _ ≫ ((δ F _ _ ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) ⊗ₘ (Z.u g).hom)) ≫ _ =
      _ ≫ δ F _ _ ≫ ((X.u g).hom ⊗ₘ (δ F _ _ ≫ ((Y.u g).hom ⊗ₘ (Z.u g).hom)))
    rw [← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom,
      Category.assoc, Category.assoc, associator_naturality, Functor.OplaxMonoidal.associativity_assoc]

/-- The left unitor lifts to the equivariantization. -/
def leftUnitorIso (X : EquivariantObject G C) : tensorObj (tensorUnit G C) X ≅ X :=
  isoMk (λ_ X.obj) fun g ↦ by
    change (δ (act C g) _ _ ≫ (η (act C g) ⊗ₘ (X.u g).hom)) ≫ _ = _
    rw [δ_comp_η_tensorHom, Category.assoc, Category.assoc, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]

/-- The right unitor lifts to the equivariantization. -/
def rightUnitorIso (X : EquivariantObject G C) : tensorObj X (tensorUnit G C) ≅ X :=
  isoMk (ρ_ X.obj) fun g ↦ by
    change (δ (act C g) _ _ ≫ ((X.u g).hom ⊗ₘ η (act C g))) ≫ _ = _
    rw [δ_comp_tensorHom_η, Category.assoc, Category.assoc, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]

/-- The tensor operations and structural isomorphisms on equivariant objects. -/
@[instance_reducible] def equivariantMonoidalStruct : MonoidalCategoryStruct (EquivariantObject G C) where
  tensorObj := tensorObj
  tensorUnit := tensorUnit G C
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

attribute [local instance] equivariantMonoidalStruct

/-- The forgetful functor sends each tensor operation to its counterpart in the original category. -/
def inducingData : Monoidal.InducingFunctorData (forget G C) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X {Y Z} f := by
    change (𝟙 X.obj ⊗ₘ f.hom) = 𝟙 _ ≫ (X.obj ◁ f.hom) ≫ 𝟙 _
    simp
  whiskerRight_eq f Y := by
    change (f.hom ⊗ₘ 𝟙 Y.obj) = 𝟙 _ ≫ (f.hom ▷ Y.obj) ≫ 𝟙 _
    simp
  tensorHom_eq f p := by
    change (f.hom ⊗ₘ p.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ p.hom) ≫ 𝟙 _
    simp
  associator_eq X Y Z := by
    change (α_ X.obj Y.obj Z.obj).hom = _
    simp [forget]
    change _ = 𝟙 _ ≫ (𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj) ≫ (α_ X.obj Y.obj Z.obj).hom
    simp
  leftUnitor_eq X := by
    change (λ_ X.obj).hom = _
    simp [forget]
    change _ = 𝟙 _ ≫ (𝟙 (𝟙_ C) ▷ X.obj) ≫ (λ_ X.obj).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.obj).hom = _
    simp [forget]
    change _ = 𝟙 _ ≫ (X.obj ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ X.obj).hom
    simp

/-- The equivariantization inherits the monoidal structure of `C` (§2.7). -/
instance : MonoidalCategory (EquivariantObject G C) := Monoidal.induced _ inducingData

/-- The forgetful functor preserves the tensor product and unit with identity comparisons. -/
instance : (forget G C).Monoidal := (Monoidal.fromInducedCoreMonoidal _ inducingData).toMonoidal

variable [BraidedCategory C] [IsBraidedGroupAction G C]

/-- The underlying braiding is an equivariant isomorphism for a braided action. -/
def braidingIso (X Y : EquivariantObject G C) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (β_ X.obj Y.obj) fun g ↦ by
    let F := act C g
    let := IsBraidedGroupAction.braidedFunctor (C := C) g
    change (δ F _ _ ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) ≫ (β_ X.obj Y.obj).hom =
      F.map (β_ X.obj Y.obj).hom ≫ δ F _ _ ≫ ((Y.u g).hom ⊗ₘ (X.u g).hom)
    rw [Category.assoc, BraidedCategory.braiding_naturality, F.map_braiding]
    simp only [Category.assoc, μ_δ_assoc]

/-- For a braided action the original braiding gives an equivariant isomorphism (§8.23.6). -/
instance : BraidedCategory (EquivariantObject G C) :=
  BraidedCategory.ofFaithful (forget G C) braidingIso fun X Y ↦ by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp

/-- The forgetful functor of a braided equivariantization preserves the braiding. -/
instance : (forget G C).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp

end EquivariantObject

end EquivariantTensor

end CatLib
