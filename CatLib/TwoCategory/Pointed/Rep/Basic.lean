/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:38:14 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Basic
public import CatLib.TwoCategory.TwoVect.Rank
public import CatLib.TensorCategory.Module.InvertibleAction
public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.CategoryTheory.Monoidal.SkeletalCocycle
public import CatLib.Models.GradedVec.TwistedFusion

/-! # Weak actions in 2Vect

A weak left action of a monoidal category `A` on a 2-vector space `M`
assigns an additive linear endofunctor to every object. The comparison
`(a ⊗ b) ⊙ₗ m ≅ a ⊙ₗ (b ⊙ₗ m)` and the unitor satisfy the action
pentagon and triangle. Taking `A` to be a categorical group gives its
2-representations. A discrete group gives ordinary weak actions.
See Elgueta, *Representation theory of 2-groups on Kapranov and
Voevodsky's 2-vector spaces*, §4, and EGNO §7.4 for the module model.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
universe u v t

/-- The linearized, possibly anomalous model. The tensor product on the
acting category has associator `ω(g,h,l)` on homogeneous vectors. -/
abbrev Rep {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω) := ModCat.{u,u+1} k (TwistedGradedVec ω hω)

/-- A weak action on a finite semisimple category. We only require
linearity in the module variable, so `A` can itself be a groupoid. -/
structure WeakAction (k : Type u) [Field k] (A : Type t) [Category.{v} A] [MonoidalCategory A]
    extends TwoVect.{u,u+1} k where
  [action : MonoidalLeftAction A carrier]
  [additive (a : A) : (actionLeft carrier a).Additive]
  [linearAct (a : A) : (actionLeft carrier a).Linear k]

/-- A group acts via its discrete monoidal category. -/
abbrev GroupAction (k : Type u) [Field k] (G : Type t) [Group G] := WeakAction k (Discrete G)

/-- Representations of a skeletal 2-group with `π₀ = G`, `π₁ = B`, action
`ρ` and associator `κ`. The action on coefficients may be nontrivial. -/
abbrev TwoGroupAction (k : Type u) [Field k] {G : Type t} [Group G] {B : Type v} [CommGroup B]
    {ρ : G →* MulAut B} {κ : G → G → G → B} (hκ : IsTwistedThreeCocycle ρ κ) :=
  WeakAction k (CategoricalGroupModel ρ κ hκ)

namespace WeakAction
variable {k : Type u} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {M N : WeakAction k A}

instance : CoeSort (WeakAction k A) (Type (u+1)) := ⟨fun M => M.carrier⟩
attribute [instance] action additive linearAct

/-- Intertwiners are right exact linear functors equipped with a strong
lineator. Their 2-cells are the modifications of those intertwiners. -/
instance : Quiver (WeakAction k A) where
  Hom M N := RightExactModuleFunctor A M N k

/-- The bicategory of actions uses ordinary composition on underlying
functors and pasting of the intertwiner isomorphisms. -/
instance bicategory : Bicategory.{u+1, max (u+1) t} (WeakAction k A) where
  id M := 𝟙_ (RightExactModuleFunctor A M M k)
  comp {M _ _} F G := (RightExactModuleFunctor.postcompose M G).obj F
  homCategory M N := inferInstanceAs (Category (RightExactModuleFunctor A M N k))
  whiskerLeft {_ _ P} F _ _ η := (RightExactModuleFunctor.precompose P F).map η
  whiskerRight {M _ _} {_ _} η G := (RightExactModuleFunctor.postcompose M G).map η
  associator := RightExactModuleFunctor.compAssoc
  leftUnitor := RightExactModuleFunctor.idComp
  rightUnitor := RightExactModuleFunctor.compId
  whiskerLeft_id {_ _ P} F G := (RightExactModuleFunctor.precompose P F).map_id G
  whiskerLeft_comp {_ _ P} F _ _ _ η θ := (RightExactModuleFunctor.precompose P F).map_comp η θ
  id_whiskerLeft η := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (show η.hom.hom = 𝟙 _ ≫ η.hom.hom ≫ 𝟙 _ by simp))
  comp_whiskerLeft F G _ _ η := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (show Functor.whiskerLeft (F.obj.toFunctor ⋙ G.obj.toFunctor) η.hom.hom = 𝟙 _ ≫
      Functor.whiskerLeft (F.obj.toFunctor ⋙ G.obj.toFunctor) η.hom.hom ≫ 𝟙 _ by simp))
  id_whiskerRight {M _ _} F G := (RightExactModuleFunctor.postcompose M G).map_id F
  comp_whiskerRight {M _ _} {_ _ _} η θ G := (RightExactModuleFunctor.postcompose M G).map_comp η θ
  whiskerRight_id η := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (show η.hom.hom = 𝟙 _ ≫ η.hom.hom ≫ 𝟙 _ by simp))
  whiskerRight_comp η G H := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (show Functor.whiskerRight η.hom.hom (G.obj.toFunctor ⋙ H.obj.toFunctor) = 𝟙 _ ≫
      Functor.whiskerRight η.hom.hom (G.obj.toFunctor ⋙ H.obj.toFunctor) ≫ 𝟙 _ by simp))
  whisker_assoc F _ _ η H := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (Functor.whiskerRight_left F.obj.toFunctor η.hom.hom H.obj.toFunctor))
  whisker_exchange η θ := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (Functor.whiskerLeft_comp_whiskerRight η.hom.hom θ.hom.hom))
  pentagon F G H K := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (Functor.pentagon F.obj.toFunctor G.obj.toFunctor H.obj.toFunctor K.obj.toFunctor))
  triangle F G := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (Functor.triangle F.obj.toFunctor G.obj.toFunctor))

/-- The action of `a` is a 1-cell of 2Vect. -/
def act (M : WeakAction k A) (a : A) : M.toTwoVect ⟶ M.toTwoVect :=
  TwoVect.homOf (actionLeft M.carrier a)

/-- The action of a 2-group object is an equivalence in 2Vect. -/
def actEquivalence (M : WeakAction k A) (group : IsCategoricalGroup A) (a : A) :
    Bicategory.Equivalence M.toTwoVect M.toTwoVect := by
  let := (group.invertible a).isEquivalence_actionLeft M.carrier
  let E := (actionLeft M.carrier a).asEquivalence
  let : E.functor.Additive := inferInstanceAs (actionLeft M.carrier a).Additive
  let : E.functor.Linear k := inferInstanceAs ((actionLeft M.carrier a).Linear k)
  exact TwoVect.ofEquivalence E

/-- Written in diagrammatic composition order, the left action has
compositor `T(ab) ≅ T(b) ≫ T(a)`. -/
def actMul (M : WeakAction k A) (a b : A) : M.act (a ⊗ b) ≅ M.act b ≫ M.act a :=
  ObjectProperty.isoMk _ (((actionAssocNatIso A M.carrier).app a).app b)

/-- The unitor `T(1) ≅ 𝟙 M` is a 2-isomorphism of 2Vect. -/
def actUnit (M : WeakAction k A) : M.act (𝟙_ A) ≅ 𝟙 M.toTwoVect :=
  ObjectProperty.isoMk _ (actionUnitNatIso A M.carrier)

/-- The underlying linear functor of an intertwiner. -/
def underlying (F : M ⟶ N) : M.toTwoVect ⟶ N.toTwoVect := ⟨F.obj.toFunctor, F.property⟩

/-- The structure isomorphism of an intertwiner at a group object. -/
def intertwine (F : M ⟶ N) (a : A) :
    underlying F ≫ N.act a ≅ M.act a ≫ underlying F :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun m => Functor.LeftLinear.μₗIso F.obj.toFunctor a m)
    (fun {_ _} f => Functor.LaxLeftLinear.μₗ_naturality_right F.obj.toFunctor a f))

/-- A modification is equivariant at every `a`. -/
theorem modification {F G : M ⟶ N} (η : F ⟶ G) (a : A) (m : M) :
    (intertwine F a).hom.hom.app m ≫ η.hom.hom.app (a ⊙ₗ m) =
      a ⊴ₗ η.hom.hom.app m ≫ (intertwine G a).hom.hom.app m := η.hom.comm a m

section Restriction
variable {C : Type*} [Category.{u} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    (e : A ⥤ C) [e.Monoidal]

/-- Restrict a module category along a monoidal functor. -/
def restrict (M : ModCat.{u,u+1} k C) : WeakAction k A where
  toTwoVect := M.toTwoVect
  action := RestrictAction.action e M.carrier
  additive a := inferInstanceAs (actionLeft M.carrier (e.obj a)).Additive
  linearAct a := inferInstanceAs ((actionLeft M.carrier (e.obj a)).Linear k)

/-- Restrict intertwiners and modifications. No change is made to
underlying functors or natural transformations. -/
def restriction (M N : ModCat.{u,u+1} k C) : (M ⟶ N) ⥤ (restrict e M ⟶ restrict e N) where
  obj F := ⟨RestrictAction.restrict (M := M.carrier) (N := N.carrier) e F.obj, F.property⟩
  map η := ObjectProperty.homMk ((RestrictAction.restriction e M.carrier N.carrier).map η.hom)

end Restriction
end WeakAction
end CatLib.TwoCategory.Pointed
