/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:54:13 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Deligne
public import CatLib.TwoCategory.Modules.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Functor.Currying

/-! # Internal left modules in 2Vect

Fix a 2-vector space `A` with its algebra product and unit on pure tensors,
i.e. a monoidal structure on `A.carrier`. An internal action is a 1-cell
`A ⊠ M ⟶ M`. Restricting this 1-cell to pure tensors and currying gives
a functor from `A` to endofunctors of `M`. Its strong monoidal structure
consists of the unit and associativity isomorphisms with their coherence
laws. The monoidal opposite accounts for the order of composition.

The comparison with ordinary module categories (EGNO §7.1) goes in both
directions. Restriction gives a linear module action because every object
of `A` is projective. Extension uses the Deligne universal property and
transports the coherence isomorphisms along the counit of that equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A M : TwoVect.{u,u+1} k}

/-- The restriction of `L` sends `a` to the endofunctor `m ↦ L(a ⊠ m)`. -/
def restrictAction (L : tensor A M ⟶ M) : A ⥤ (M ⥤ M)ᴹᵒᵖ :=
  Functor.curry.obj ((deligne A M).tensor.obj ⋙ L.obj) ⋙ mopFunctor _

/-- A left module in the pure tensor presentation of 2Vect. The comparisons
`L((a ⊗ b) ⊠ m) ≅ L(a ⊠ L(b ⊠ m))` and `L(𝟙 ⊠ m) ≅ m` are encoded by
the strong monoidal structure on the curried restriction of `L`. -/
structure InternalModule (A : TwoVect.{u,u+1} k) [MonoidalCategory A.carrier] where
  space : TwoVect.{u,u+1} k
  act : tensor A space ⟶ space
  [coherence : (restrictAction act).Monoidal]

namespace InternalModule

variable [MonoidalCategory A.carrier] (P : InternalModule A)

/-- The ordinary action on objects is `a ⊙ₗ m = P.act(a ⊠ m)`. -/
@[instance_reducible] def action : MonoidalLeftAction A.carrier P.space.carrier :=
  letI := P.coherence
  actionOfMonoidalFunctorToEndofunctorMop (restrictAction P.act)

/-- The external module category of an internal module. -/
def external : ModCat.{u,u+1} k A.carrier := by
  letI := P.action
  have h := ((tensorHomEquivalence A P.space P.space).functor.obj P.act).property
  refine { toTwoVect := P.space, action := P.action, linearAction := ?_ }
  refine { additive_left := fun a => ?_, linear_left := fun a => (h.2 a).2,
           linear_right := fun m => (h.1 m).2, leftExact_right := fun m => ?_,
           rightExact_right := fun m => (h.1 m).1 }
  · exact rightExactFunctor_le_additiveFunctor _ _ _ (h.2 a).1
  · let (x : A) := projective_of_semisimple A.semisimple x
    let : (actionRight A.carrier m).Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (h.1 m).1
    exact (exact_of_all_projective (actionRight A.carrier m)).1

theorem external_action (a : A) (m : P.external) :
    a ⊙ₗ m = P.act.obj.obj ((deligne A P.space).tensor.obj.obj (a, m)) := rfl

/-- The action associator, evaluated at three objects. -/
def assoc (a b : A) (m : P.external) :
    (a ⊗ b) ⊙ₗ m ≅ a ⊙ₗ (b ⊙ₗ m) := αₗ a b m

/-- The action unitor, evaluated at one object. -/
def unit (m : P.external) : (𝟙_ A.carrier) ⊙ₗ m ≅ m := λₗ[A.carrier] m

variable (N : ModCat.{u,u+1} k A.carrier)

/-- The bifunctor of an ordinary action is right exact in both variables.
For the module variable this follows from semisimplicity. -/
def bifunctor : RightExactBilinearFunctor k A N N := by
  refine ⟨Functor.uncurry.obj (curriedAction A.carrier N.carrier), ?_, ?_⟩
  · intro m
    let e : actionRight A.carrier m ≅ Prod.sectL A.carrier m ⋙
        Functor.uncurry.obj (curriedAction A.carrier N.carrier) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro x y f
        change f ⊵ₗ m ≫ 𝟙 _ = 𝟙 _ ≫ f ⊵ₗ m ≫ y ⊴ₗ 𝟙 m
        rw [actionHomRight_id, Category.id_comp])
    exact rightExactLinear_of_iso (F := actionRight A.carrier m)
      ⟨inferInstanceAs (PreservesFiniteColimits (actionRight A.carrier m)), inferInstance⟩ e
  · intro a
    let e : actionLeft N.carrier a ≅ Prod.sectR a N.carrier ⋙
        Functor.uncurry.obj (curriedAction A.carrier N.carrier) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro x y f
        change a ⊴ₗ f ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 a ⊵ₗ x ≫ a ⊴ₗ f
        rw [id_actionHomLeft, Category.id_comp, Category.id_comp, Category.comp_id])
    let (m : N) := projective_of_semisimple N.semisimple m
    exact rightExactLinear_of_iso (F := actionLeft N.carrier a)
      ⟨(exact_of_all_projective (actionLeft N.carrier a)).2, inferInstance⟩ e

/-- The action 1-cell is the extension of `(a,m) ↦ a ⊙ₗ m`. -/
def liftAction : tensor A N.toTwoVect ⟶ N.toTwoVect :=
  (deligne A N.toTwoVect).lift (bifunctor N)

/-- Currying the Deligne comparison gives the isomorphism used for
transport of both unit and associativity. -/
def comparisonIso : curriedActionMop A.carrier N.carrier ≅ restrictAction (liftAction N) :=
  Functor.isoWhiskerRight ((Functor.currying.unitIso.app (curriedAction A.carrier N.carrier)) ≪≫
    Functor.curry.mapIso ((deligne A N.toTwoVect).liftIso (bifunctor N)).symm) (mopFunctor _)

/-- Extend an ordinary module category to an internal module. -/
def internalize : InternalModule A where
  space := N.toTwoVect
  act := liftAction N
  coherence := Functor.Monoidal.transport (comparisonIso N)

end InternalModule
end CatLib.TwoCategory.TwoVect
