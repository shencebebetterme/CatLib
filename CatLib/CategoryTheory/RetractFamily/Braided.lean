/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The monoidal functor induced by a homomorphism of generating families is braided when the
homomorphism respects the braidings of the members.
-/
public import CatLib.CategoryTheory.RetractFamily.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
/-! # The braided functor induced by a homomorphism of generating families -/

namespace CategoryTheory

open MonoidalCategory Limits

universe w v u v' u' uM

namespace MonoidalFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type uM} {mul : M → M → M}
  {one : M} (P : MonoidalFamily C mul one)

variable [BraidedCategory C]

/-- The braiding of two members, as a morphism between members. -/
def braid (m n : M) : P.obj (mul m n) ⟶ P.obj (mul n m) :=
  (P.μ m n).inv ≫ (β_ (P.obj m) (P.obj n)).hom ≫ (P.μ n m).hom

end MonoidalFamily

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {C' : Type u'} [Category.{v'} C']
  [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {M : Type uM} {mul : M → M → M} {one : M} {P : MonoidalFamily C mul one}
  {P' : MonoidalFamily C' mul one}

namespace FamilyHom

end FamilyHom

namespace MonoidalFamilyHom

variable (Φ : MonoidalFamilyHom k P P')

variable [BraidedCategory C] [BraidedCategory C']

variable [MonoidalPreadditive C] [MonoidalPreadditive C']

/-- The matrix of a braiding: its entries are the braidings of the members, followed by the
tensor products of the entries of the two idempotent matrices. -/
theorem _root_.CategoryTheory.RetractPres.entry_braiding {I J : Type} [Fintype I] [Fintype J]
    {d : I → M} {e : J → M} {Y Z : C} (p : RetractPres P.obj d Y) (q : RetractPres P.obj e Z)
    (x : I × J) (y : J × I) :
    (p.tensor P q).entry (q.tensor P p) (β_ Y Z).hom x y =
      P.braid (d x.1) (e x.2) ≫
        P.tensorHom (q.entry q (𝟙 Z) x.2 y.1) (p.entry p (𝟙 Y) x.1 y.2) := by
  simp only [RetractPres.entry, RetractPres.tensor, MonoidalFamily.braid, MonoidalFamily.tensorHom,
    Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc]

variable {I J : Type} [Fintype I] [Fintype J] {d : I → M} {e : J → M}
  {Y Z : C} {Y' Z' : C'} {p : RetractPres P.obj d Y} {q : RetractPres P.obj e Z}
  {p' : RetractPres P'.obj d Y'} {q' : RetractPres P'.obj e Z'}

/-- The braidings of objects with matched presentations correspond, when those of members do. -/
theorem rel_braiding (hβ : ∀ m n, Φ.hom _ _ (P.braid m n) = P'.braid m n)
    (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) (hq : Φ.Rel q q q' q' (𝟙 Z) (𝟙 Z')) :
    Φ.Rel (p.tensor P q) (q.tensor P p) (p'.tensor P' q') (q'.tensor P' p') (β_ Y Z).hom
      (β_ Y' Z').hom := by
  intro x y
  rw [RetractPres.entry_braiding, RetractPres.entry_braiding, Φ.map_comp, hβ,
    Φ.map_tensorHom, hq x.2 y.1, hp x.1 y.2]

section Extension

variable [HasFiniteBiproducts C'] [IsIdempotentComplete C'] (g : RetractPres.Generates P.obj)
  (hβ : ∀ m n, Φ.hom _ _ (P.braid m n) = P'.braid m n)

end Extension

end MonoidalFamilyHom

end CategoryTheory
