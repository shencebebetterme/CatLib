/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:41:18 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-! # Summing a family of objects

The biproduct functor on the category of tuples is left adjoint to the
constant tuple functor. This formulation uses the pointwise category on
functions, including tuples indexed by an empty type.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Pi
open Limits
set_option backward.isDefEq.respectTransparency false

variable (I M : Type*) [Category* M] [HasZeroMorphisms M] [HasBiproductsOfShape I M]

/-- Sum the entries of a tuple and use the block diagonal map on arrows. -/
def biproductFunctor : (I → M) ⥤ M where
  obj X := ⨁ X
  map f := biproduct.map f
  map_id X := by
    apply biproduct.hom_ext'
    intro i
    simp
  map_comp f g := by
    apply biproduct.hom_ext'
    intro i
    simp

/-- Maps out of the biproduct are families of maps out of its summands. -/
def biproductAdjunction :
    biproductFunctor I M ⊣ (Functor.pi' fun _ : I => 𝟭 M) :=
  Adjunction.mkOfHomEquiv {
    homEquiv X Y := {
      toFun f i := biproduct.ι X i ≫ f
      invFun g := biproduct.desc g
      left_inv f := by
        apply biproduct.hom_ext'
        intro i
        simp
      right_inv g := funext fun i => biproduct.ι_desc g i }
    homEquiv_naturality_left_symm f g := (biproduct.map_desc f g).symm
    homEquiv_naturality_right f g := funext fun i => (Category.assoc _ f g).symm }

end CategoryTheory.Pi
