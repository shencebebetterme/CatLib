/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:40:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneDominance
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Descent of a family of balanced bifunctors

A functorial family `B_p(m,n)` descends to a functorial family
`Y_p : M ⊠_D N ⥤ X`. With every object of the parameter category projective,
the bifunctor `Y(l,p)` is separately right exact and linear as soon as
`B_p(m,n)` is right exact and linear in all three inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v

variable {k : Type*} [Field k] {D M N P L : Type*} {X : Type u}
    [Category* D] [Category* M] [Category* N] [Category* P] [Category* L] [Category.{v} X]
    [MonoidalCategory D] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [Abelian M] [Abelian N] [Abelian L] [Abelian X]
    [Linear k M] [Linear k N] [Linear k L] [Linear k X]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := L) k)
    (B : P ⥤ RightExactBalancedFunctor D M N X k)
attribute [local instance] universal
local notation "b" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)

/-- Extend each balanced bifunctor to `L`, functorially in `p`. -/
def liftFamily : P ⥤ L ⥤ X :=
  B ⋙ (relativeDeligneRestriction X k T.tensor).asEquivalence.inverse ⋙ (rightExactLinear k L X).ι

theorem liftFamily_exact (p : P) : rightExactLinear k L X ((T.liftFamily B).obj p) :=
  (T.lift (B.obj p)).property

/-- The canonical comparison `Y_p(m ⊠ n) ≅ B_p(m,n)`. -/
def familyIso (p : P) (m : M) (n : N) : ((T.liftFamily B).obj p).obj (b m n) ≅
    (B.obj p).obj.toFunctor.obj (m,n) :=
  (BalancedBifunctor.forget.mapIso (T.liftIso (B.obj p))).app (m,n)

@[reassoc] theorem familyIso_natural {p q : P} (f : p ⟶ q) (m : M) (n : N) :
    ((T.liftFamily B).map f).app (b m n) ≫ (T.familyIso B q m n).hom =
      (T.familyIso B p m n).hom ≫ (B.map f).hom.hom.app (m,n) := by
  let r := (relativeDeligneRestriction X k T.tensor).asEquivalence
  exact congrArg (fun a => a.hom.hom.app (m,n)) (r.counit.naturality (B.map f))

@[reassoc] theorem familyIso_input (p : P) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    ((T.liftFamily B).obj p).map (T.tensor.obj.toFunctor.map (f ×ₘ g)) ≫
      (T.familyIso B p m' n').hom =
    (T.familyIso B p m n).hom ≫ (B.obj p).obj.toFunctor.map (f ×ₘ g) :=
  (T.liftIso (B.obj p)).hom.hom.naturality (f ×ₘ g)

/-- The descended bifunctor `Y(l,p)` in tensor-product order. -/
def familyBifunctor : L × P ⥤ X := Functor.uncurry.obj (T.liftFamily B).flip

theorem familyBifunctor_map {l l' : L} (f : l ⟶ l') {p q : P} (g : p ⟶ q) :
    (T.familyBifunctor B).map (f ×ₘ g) =
      ((T.liftFamily B).obj p).map f ≫ ((T.liftFamily B).map g).app l' := rfl

@[simp] theorem familyBifunctor_first {l l' : L} (f : l ⟶ l') (p : P) :
    (T.familyBifunctor B).map (f ×ₘ 𝟙 p) = ((T.liftFamily B).obj p).map f := by
  rw [familyBifunctor_map, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]

@[simp] theorem familyBifunctor_second (l : L) {p q : P} (g : p ⟶ q) :
    (T.familyBifunctor B).map (𝟙 l ×ₘ g) = ((T.liftFamily B).map g).app l := by
  rw [familyBifunctor_map, CategoryTheory.Functor.map_id, Category.id_comp]

variable [Abelian P] [Linear k P] [∀ p : P, Projective p]

/-- For a semisimple parameter, additivity and linearity on the pure
tensors imply separate right exactness of the descended pairing. -/
theorem familyBifunctor_exact
    (add : ∀ {p q : P} (f g : p ⟶ q) m n, (B.map (f+g)).hom.hom.app (m,n) =
      (B.map f).hom.hom.app (m,n) + (B.map g).hom.hom.app (m,n))
    (smul : ∀ {p q : P} (f : p ⟶ q) (r : k) m n, (B.map (r • f)).hom.hom.app (m,n) =
      r • (B.map f).hom.hom.app (m,n)) :
    rightExactBilinear k L P X (T.familyBifunctor B) := by
  constructor
  · intro p
    let F := (T.liftFamily B).obj p
    let : PreservesFiniteColimits F := (T.liftFamily_exact B p).1
    let : F.Linear k := (T.liftFamily_exact B p).2
    let i : F ≅ Prod.sectL L p ⋙ T.familyBifunctor B := NatIso.ofComponents
      (fun _ => Iso.refl _) (by
        intro l l' f
        exact (Category.comp_id _).trans ((T.familyBifunctor_first B f p).symm.trans
          (Category.id_comp _).symm))
    exact ⟨preservesFiniteColimits_of_natIso i, Functor.linear_of_iso k i⟩
  · intro l
    let Y := T.liftFamily B
    let (p : P) : PreservesFiniteColimits (Y.obj p) := (T.liftFamily_exact B p).1
    let (p : P) : (Y.obj p).Linear k := (T.liftFamily_exact B p).2
    let F := Prod.sectR l P ⋙ T.familyBifunctor B
    have ev {p q : P} (f : p ⟶ q) : F.map f = (Y.map f).app l := T.familyBifunctor_second B l f
    let : F.Additive := by
      constructor
      intro p q f g
      have w : Y.map (f+g) = Y.map f + Y.map g := by
        apply T.natTrans_ext
        intro m n
        apply (cancel_mono (T.familyIso B q m n).hom).mp
        change _ = (((T.liftFamily B).map f).app _ + ((T.liftFamily B).map g).app _) ≫ _
        rw [Preadditive.add_comp, familyIso_natural, familyIso_natural, familyIso_natural, add,
          Preadditive.comp_add]
      rw [ev, w, ev, ev]
      rfl
    refine ⟨(exact_of_all_projective F).2, ?_⟩
    change F.Linear k
    constructor
    intro p q f r
    have w : Y.map (r • f) = r • Y.map f := by
      apply T.natTrans_ext
      intro m n
      apply (cancel_mono (T.familyIso B q m n).hom).mp
      change _ = (r • ((T.liftFamily B).map f).app _) ≫ _
      rw [Linear.smul_comp, familyIso_natural, familyIso_natural, smul, Linear.comp_smul]
    rw [ev, w, ev]
    rfl

end CatLib.RelativeDeligneTensorProduct
