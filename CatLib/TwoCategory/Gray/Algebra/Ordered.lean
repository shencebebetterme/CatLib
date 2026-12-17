/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:59:56 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Morphism
public import CatLib.TwoCategory.Gray.Ordered
public import Mathlib.CategoryTheory.Category.GaloisConnection

/-! # Algebras and internal modules of an ordered Gray monoid

In a preordered monoid `P`, an algebra amounts to `1 ≤ a` and
`a * a ≤ a`. Its left modules are the objects with `a * x ≤ x`.
Bundled left modules form a preorder. The adjunction between
`x ↦ a * x` and forgetting the action comes from the Galois connection
`a * x ≤ m ↔ x ≤ m` for every module `m`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [Preorder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {a b x y : P}

local instance algebraThin (U V : LocallyDiscrete P) : Subsingleton (U ⟶ V) :=
  ⟨fun _ _ => Discrete.ext (Subsingleton.elim _ _)⟩

/-- The two inequalities supply the unit and product. All comparisons
are the unique isomorphisms in their respective hom categories. -/
def algebra (i : 1 ≤ a) (m : a * a ≤ a) : Gray.Algebra (gray P) ⟨a⟩ where
  mul := ⟨homOfLE m⟩
  one := ⟨homOfLE i⟩
  assoc := eqToIso (Subsingleton.elim _ _)
  left := eqToIso (Subsingleton.elim _ _)
  right := eqToIso (Subsingleton.elim _ _)
  pentagon := Iso.ext (Subsingleton.elim _ _)
  triangle := Iso.ext (Subsingleton.elim _ _)

/-- In the ordered model the two inequalities are necessary and sufficient. -/
theorem algebra_iff (a : P) :
    Nonempty (Gray.Algebra (gray P) ⟨a⟩) ↔ 1 ≤ a ∧ a * a ≤ a :=
  ⟨fun ⟨S⟩ => ⟨leOfHom S.one.as, leOfHom S.mul.as⟩, fun ⟨i,m⟩ => ⟨algebra i m⟩⟩

variable (S : Gray.Algebra (gray P) ⟨a⟩) (T : Gray.Algebra (gray P) ⟨b⟩)

/-- A comparison between algebra objects is a strong algebra map. -/
def hom (p : a ≤ b) : S.Hom T where
  hom := ⟨homOfLE p⟩
  mul := eqToIso (Subsingleton.elim _ _)
  one := eqToIso (Subsingleton.elim _ _)
  assoc := Iso.ext (Subsingleton.elim _ _)
  left := Iso.ext (Subsingleton.elim _ _)
  right := Iso.ext (Subsingleton.elim _ _)

theorem hom_iff : Nonempty (S.Hom T) ↔ a ≤ b :=
  ⟨fun ⟨F⟩ => leOfHom F.hom.as, fun p => ⟨hom S T p⟩⟩

/-- Construct the internal action map and its coherence cells. -/
def action (p : a * x ≤ x) : S.LeftModule ⟨x⟩ where
  act := ⟨homOfLE p⟩
  assoc := eqToIso (Subsingleton.elim _ _)
  left := eqToIso (Subsingleton.elim _ _)
  pentagon := Iso.ext (Subsingleton.elim _ _)
  triangle := Iso.ext (Subsingleton.elim _ _)

theorem module_iff (x : P) : Nonempty (S.LeftModule ⟨x⟩) ↔ a * x ≤ x :=
  ⟨fun ⟨M⟩ => leOfHom M.act.as, fun p => ⟨action S p⟩⟩

/-- Every inequality lifts to a module map over the given algebra map. -/
def moduleHom {S : Gray.Algebra (gray P) ⟨a⟩} {T : Gray.Algebra (gray P) ⟨b⟩}
    (F : S.Hom T) (M : S.LeftModule ⟨x⟩) (N : T.LeftModule ⟨y⟩) (h : x ≤ y) :
    M.Hom F N where
  hom := ⟨homOfLE h⟩
  act := eqToIso (Subsingleton.elim _ _)
  assoc := Iso.ext (Subsingleton.elim _ _)
  left := Iso.ext (Subsingleton.elim _ _)

/-- A module together with its underlying object of `P`. -/
structure Module where
  /-- Underlying object. -/
  obj : P
  /-- Chosen coherent left action. -/
  act : S.LeftModule ⟨obj⟩

instance : Preorder (Module S) := Preorder.lift Module.obj

/-- The arrows of the module preorder represent actual equivariant
1-morphisms over the identity on `a`. -/
def moduleHomEquiv (M N : Module S) :
    (M ⟶ N) ≃ M.act.Hom (hom S S le_rfl) N.act where
  toFun u := moduleHom _ _ _ (leOfHom u)
  invFun F := homOfLE (leOfHom F.hom.as)
  left_inv _ := Subsingleton.elim _ _
  right_inv F := by
    obtain ⟨f,e,p,q⟩ := F
    cases f
    congr 1

/-- The free module on `x` has carrier `a * x` and action induced by multiplication. -/
def free (x : P) : Module S where
  obj := a * x
  act := action S (by
    rw [← mul_assoc]
    exact mul_le_mul' (leOfHom S.mul.as) le_rfl)

/-- The free module satisfies the order form of the universal property. -/
theorem free_gc : GaloisConnection (free S) Module.obj := by
  intro x M
  change a * x ≤ M.obj ↔ x ≤ M.obj
  constructor
  · intro h
    exact le_trans ((one_mul x).symm.le.trans (mul_le_mul' (leOfHom S.one.as) le_rfl)) h
  · intro h
    exact (mul_le_mul' le_rfl h).trans (leOfHom M.act.act.as)

/-- The free-module functor `x ↦ a * x`. -/
def freeFunctor : P ⥤ Module S := (free_gc S).monotone_l.functor

/-- The forgetful functor `(x, act) ↦ x`. -/
def forget : Module S ⥤ P := (free_gc S).monotone_u.functor

/-- The free/forgetful adjunction on the bundled internal modules. -/
def freeAdjunction : freeFunctor S ⊣ forget S := (free_gc S).adjunction

end CatLib.TwoCategory.Gray.Ordered
