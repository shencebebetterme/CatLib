/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.SingleObj
public import CatLib.Models.SuperVectorSpaces.ParityGroup

@[expose] public section
open CatLib.SuperVectorSpaces (ParityGroup)
/-! # Superspaces -/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CatLib.TwoCategory

/-- The category with one object whose morphisms are the elements of `ℤ/2`. -/
abbrev ParityCat : Type := SingleObj ParityGroup.{u}

/-- Multiplication of morphisms of the category of `ℤ/2`, a functor as the group is commutative. -/
def ParityCat.mulFunctor : ParityCat.{u} × ParityCat.{u} ⥤ ParityCat.{u} where
  obj _ := SingleObj.star _
  map f := (@id ParityGroup f.1 * @id ParityGroup f.2 : ParityGroup)
  map_id _ := mul_one (1 : ParityGroup.{u})
  map_comp f g :=
    mul_mul_mul_comm (@id ParityGroup.{u} g.1) (@id ParityGroup f.1) (@id ParityGroup g.2) (@id ParityGroup f.2)

/-- The simplicial group `Bℤ/2`: the classifying space `K(ℤ/2, 1)`, as the nerve of the category
with one object whose two morphisms form the group `ℤ/2`, equipped with the product that multiplies
two strings of elements entry by entry. It is the 2-group of braided automorphisms of the category
of super vector spaces (`CatLib.TwoCategory.BZTwo.exists_equiv_automorphisms`).

See more: dhjnppry-classification-fusion-2 p.8
Convention: the group structure is the strict one of a monoid object of simplicial sets, every element being its own inverse; the simplicial set is lifted to the universe of the spaces it acts on. -/
def BZTwo : Mon SSet.{u} where
  X := nerve ParityCat.{u}
  mon.one := { app := fun _ => ↾fun _ => ((Functor.const _).obj (SingleObj.star ParityGroup.{u}) :
    ComposableArrows ParityCat.{u} _) }
  mon.mul := { app := fun _ => ↾fun x => (Functor.prod' x.1 x.2) ⋙ ParityCat.mulFunctor }
  mon.one_mul := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact one_mul (_ : ParityGroup)
  mon.mul_one := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact mul_one (_ : ParityGroup)
  mon.mul_assoc := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact mul_assoc (_ : ParityGroup) _ _

/-- An involutive automorphism `θ` of the identity functor of a category `C`: a family of
endomorphisms commuting with every morphism and squaring to the identities.  Equivalently, an
action of the category with one object and morphisms `ℤ/2` on `C` that fixes the objects.

See more: dhjnppry-classification-fusion-2 p.8
See more: standard textbooks -/
structure IdInvolution (C : Type u) [Category.{v} C] where
  /-- The endomorphism of each object. -/
  app (X : C) : X ⟶ X
  /-- The endomorphisms commute with every morphism. -/
  naturality {X Y : C} (f : X ⟶ Y) : f ≫ app Y = app X ≫ f
  /-- Each endomorphism squares to the identity. -/
  square (X : C) : app X ≫ app X = 𝟙 X

namespace IdInvolution

variable {C : Type u} [Category.{v} C] (θ : IdInvolution C)

open scoped Classical in
/-- The endomorphism of `X` by which an element of `ℤ/2` acts. -/
noncomputable def pow (z : ParityGroup.{max u v}) (X : C) : X ⟶ X :=
  if z = 1 then 𝟙 X else θ.app X

@[simp]
theorem pow_one (X : C) : θ.pow 1 X = 𝟙 X := if_pos rfl

theorem pow_mul (a b : ParityGroup.{max u v}) (X : C) : θ.pow (a * b) X = θ.pow b X ≫ θ.pow a X := by
  have h : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
    unfold Multiplicative; decide
  have hne : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : ParityGroup.{max u v}) ≠ 1 := fun h' =>
    absurd (congrArg ULift.down h') (by decide)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
  · rw [show (ULift.up 1 : ParityGroup.{max u v}) = 1 from rfl]; simp
  · rw [show (ULift.up 1 : ParityGroup.{max u v}) = 1 from rfl]; simp
  · rw [show (ULift.up 1 : ParityGroup.{max u v}) = 1 from rfl]; simp
  · rw [show (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : ParityGroup.{max u v}) *
        ULift.up (Multiplicative.ofAdd 1) = 1 from ULift.ext (by decide)]
    simp [pow, hne, θ.square]

@[reassoc]
theorem pow_naturality (z : ParityGroup.{max u v}) {X Y : C} (f : X ⟶ Y) :
    f ≫ θ.pow z Y = θ.pow z X ≫ f := by
  unfold pow
  split
  · simp
  · exact θ.naturality f

/-- The functor by which `ℤ/2` acts on the morphisms of `C`: `(z, f) ↦ f ≫ θ^z`. -/
noncomputable def actFunctor : ParityCat.{max u v} × C ⥤ C where
  obj X := X.2
  map {X Y} f := f.2 ≫ θ.pow f.1 Y.2
  map_id X := (congrArg (_ ≫ ·) (θ.pow_one X.2)).trans (Category.id_comp _)
  map_comp {X Y Z} f g := by
    change (f.2 ≫ g.2) ≫ θ.pow (@id ParityGroup g.1 * @id ParityGroup f.1) Z.2 =
      (f.2 ≫ θ.pow f.1 Y.2) ≫ g.2 ≫ θ.pow g.1 Z.2
    rw [θ.pow_mul, Category.assoc, Category.assoc, ← θ.pow_naturality_assoc f.1 g.2]
    rfl

/-- The action of `Bℤ/2` on the nerve of `C` given by `θ`: a string of elements of `ℤ/2`
multiplies a string of morphisms of the same length entry by entry. -/
noncomputable abbrev modObj :
    ModObj (BZTwo.{max u v}.X) (nerve C : SSet.{max u v}) where
  smul := { app := fun _ => ↾fun x => (Functor.prod' x.1 x.2) ⋙ θ.actFunctor }
  one_smul := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ((congrArg (_ ≫ ·) (θ.pow_one _)).trans (Category.comp_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  mul_smul := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ((congrArg (_ ≫ ·) (θ.pow_mul _ _ _)).trans (Category.assoc _ _ _).symm).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm

end IdInvolution

/-- A *superspace*: a simplicial set with an action of the simplicial group `Bℤ/2`, which is the
2-group `Aut^br(sVect)`.  Up to natural weak equivalences these are the spaces over `K(ℤ/2, 2)`,
whose loop group `Bℤ/2` is (`CatLib.TwoCategory.Superspace.exists_over_cocycleSpace`), and the superspaces
on the classifying space of a finite group are its supergroup structures
(`StatementNotions.existsUnique_classifyingSuperspace_eq`).  A morphism of `Superspace` is a strictly
equivariant map.  These are not all the maps of superspaces, which are equivariant up to coherent
homotopy: those are the points of `Superspace.mapSpace`, for a target that is a Kan complex.  `Bℤ/2`
is the 2-group `Aut^br(sVect)` because every braided linear functor from `sVect` to itself has
exactly two monoidal isomorphisms to the identity functor, which differ by the parity
(`ComplementaryLemmas.SuperVectorAutomorphism.exists_isMonoidal_iff_eq_trans_parity`).

See more: dhjnppry-classification-fusion-2 p.8
Convention: spaces are simplicial sets, up to weak homotopy equivalence; an action is strict, every homotopy coherent action having a strict model; `Bℤ/2` is the nerve of the category with one object and two morphisms, with entrywise product. -/
abbrev Superspace : Type (u + 1) := CategoryTheory.Mod SSet.{u} BZTwo.{u}.X

/-- The nerve of a category with an involutive automorphism `θ` of its identity functor, as a
superspace: the non-trivial element of `ℤ/2` sends a morphism `f : X ⟶ Y` to `f ≫ θ Y`. -/
noncomputable def IdInvolution.superspace {C : Type u} [Category.{v} C] (θ : IdInvolution C) :
    Superspace.{max u v} :=
  { X := nerve C, mod := θ.modObj }

end CatLib.TwoCategory
