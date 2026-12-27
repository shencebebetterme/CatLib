/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:50:22 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneGenerators
public import CatLib.CategoryTheory.Abelian.DeligneGenerator
public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # Changing the target universe of a finite Deligne product

Projective generators recognize the universal property for target categories
of any object universe. The product and exterior functor stay unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false
universe w v l

/-- Change the object universe of test categories in the universal property.
The original universe allows the exterior Hom and generator criteria. -/
def retarget {k : Type l} [Field k] {C D E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    [Abelian E] [Linear k E] [FiniteAbelianCategory k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E) :
    DeligneTensorProduct.{v,w} k C D E where
  tensor := T.tensor
  universal := by
    obtain ⟨P,_,p⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
    obtain ⟨Q,_,q⟩ := FiniteAbelianCategory.exists_projective_separator (C := D) k
    let := T.projective P Q
    exact universal_of_projective_generators T.tensor P Q p q (T.isSeparator P Q p q)
      (T.exteriorHomEquiv P P Q Q).bijective

@[simp] theorem retarget_tensor {k : Type l} [Field k] {C D E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    [Abelian E] [Linear k E] [FiniteAbelianCategory k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E) :
    (T.retarget.{w}).tensor = T.tensor := rfl

end CatLib.DeligneTensorProduct
