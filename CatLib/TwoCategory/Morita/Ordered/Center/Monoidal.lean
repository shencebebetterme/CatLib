/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:50:21 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Center.Basic
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Monoidal and braided structures for the ordered center

A monotone monoid gives a monoidal preorder category, symmetric when
the monoid is commutative. For thin braided categories a functor that
preserves the unit and tensor on objects admits a braided structure.
We apply these two facts to the center of a corner and to the category
of two-sided equivariant endomorphisms of its regular bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Multiplication of a preordered monoid as a monoidal category. -/
@[instance_reducible] def monoidalOfOrder (M : Type*) [Preorder M] [Monoid M]
    [MulLeftMono M] [MulRightMono M] : MonoidalCategory M where
  tensorObj x y := x * y
  whiskerLeft x _ _ f := homOfLE (mul_le_mul' (le_refl x) f.le)
  whiskerRight f y := homOfLE (mul_le_mul' f.le (le_refl y))
  tensorUnit := 1
  associator x y z := eqToIso (mul_assoc x y z)
  leftUnitor x := eqToIso (one_mul x)
  rightUnitor x := eqToIso (mul_one x)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Commutativity gives the braiding `x * y ≅ y * x`. -/
@[instance_reducible] def symmetricOfOrder (M : Type*) [Preorder M] [CommMonoid M]
    [MulLeftMono M] [MulRightMono M] :
    letI := monoidalOfOrder M
    SymmetricCategory M :=
  letI := monoidalOfOrder M
  { braiding := fun x y => eqToIso (mul_comm x y)
    braiding_naturality_right := fun _ {_ _} _ => Subsingleton.elim _ _
    braiding_naturality_left := fun _ _ => Subsingleton.elim _ _
    hexagon_forward := fun _ _ _ => Subsingleton.elim _ _
    hexagon_reverse := fun _ _ _ => Subsingleton.elim _ _
    symmetry := fun _ _ => Subsingleton.elim _ _ }

/-- Tensor and unit equalities promote a functor to a braided functor
whenever the braided target has subsingleton homs. -/
@[instance_reducible] def braidedOfThin {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [Quiver.IsThin D] (F : C ⥤ D)
    (one : F.obj (𝟙_ C) = 𝟙_ D)
    (mul : ∀ x y, F.obj (x ⊗ y) = F.obj x ⊗ F.obj y) :
    F.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := eqToIso one.symm
    μIso := fun x y => eqToIso (mul x y).symm
    μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
    μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
    associativity := fun _ _ _ => Subsingleton.elim _ _
    left_unitality := fun _ => Subsingleton.elim _ _
    right_unitality := fun _ => Subsingleton.elim _ _ }
  braided _ _ := Subsingleton.elim _ _

namespace Alg
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    (S : Alg P)

instance : MonoidalCategory S.cornerCenter := monoidalOfOrder _
instance : SymmetricCategory S.cornerCenter := symmetricOfOrder _
instance : MonoidalCategory S.regularEnd := monoidalOfOrder _
instance : SymmetricCategory S.regularEnd := symmetricOfOrder _

/-- Translation and evaluation at the diagonal as an equivalence of categories. -/
def regularEquivalence : S.cornerCenter ≌ S.regularEnd :=
  (regularOrderIso S).equivalence

instance regularEquivalence_braided : (regularEquivalence S).functor.Braided :=
  braidedOfThin _ translate_one translate_mul

/-- Under the locally discrete lift the same comparison is a biequivalence. -/
def regularBiequivalence :
    Biequivalence (LocallyDiscrete S.cornerCenter) (LocallyDiscrete S.regularEnd) :=
  liftEquivalence (regularOrderIso S)

end Alg
end CatLib.TwoCategory.Gray.Ordered
