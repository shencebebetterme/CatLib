/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:31:30 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.CategoryTheory.Abelian.ProjectiveHom
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Exterior Hom spaces and linear representables (EGNO 1.11.2)

Before using the universal property we construct the canonical linear map
on Hom spaces for any separately right exact bilinear functor. For a pair
of projectives the tensor product of their representable functors is again
right exact and bilinear.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w t
variable {k : Type*} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]

namespace RightExactBilinearFunctor
variable (J : RightExactBilinearFunctor k C D E)

attribute [local instance] Abelian.hasFiniteBiproducts preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- Right exactness makes each first-variable slice additive. -/
theorem additiveLeft (X : D) : (Prod.sectL C X ⋙ J.obj).Additive := by
  let : PreservesFiniteColimits (Prod.sectL C X ⋙ J.obj) := (J.property.1 X).1
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Right exactness makes each second-variable slice additive. -/
theorem additiveRight (P : C) : (Prod.sectR P D ⋙ J.obj).Additive := by
  let : PreservesFiniteColimits (Prod.sectR P D ⋙ J.obj) := (J.property.2 P).1
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The canonical linear action of the bifunctor on pairs of arrows. -/
def mapTensor (P Q : C) (X Y : D) :
    ((P ⟶ Q) ⊗[k] (X ⟶ Y)) →ₗ[k] (J.obj.obj (P, X) ⟶ J.obj.obj (Q, Y)) := by
  let (X : D) : (Prod.sectL C X ⋙ J.obj).Linear k := (J.property.1 X).2
  let (P : C) : (Prod.sectR P D ⋙ J.obj).Linear k := (J.property.2 P).2
  let := J.additiveLeft
  let := J.additiveRight
  exact LinearTensorProduct.liftHom k J.obj ⟨P, X⟩ ⟨Q, Y⟩

@[simp] theorem mapTensor_tmul {P Q : C} {X Y : D} (f : P ⟶ Q) (g : X ⟶ Y) :
    J.mapTensor P Q X Y (f ⊗ₜ[k] g) = J.obj.map (f ×ₘ g) := by
  change J.obj.map (f ×ₘ 𝟙 _) ≫ J.obj.map (𝟙 _ ×ₘ g) = _
  rw [← J.obj.map_comp]
  simp

end RightExactBilinearFunctor

namespace DeligneTensorProduct

/-- Tensoring vector spaces is bilinear and exact even when the field and
the carrier spaces live in different universes. -/
def vectorTensor (k : Type*) [Field k] :
    RightExactBilinearFunctor k (ModuleCat.{v} k) (ModuleCat.{v} k) (ModuleCat.{v} k) := by
  let (M : ModuleCat.{v} k) : Projective M := ModuleCat.projective_of_free (Module.Free.chooseBasis k M)
  let B : ModuleCat.{v} k × ModuleCat.{v} k ⥤ ModuleCat.{v} k :=
    { obj := fun p => ModuleCat.of k (p.1 ⊗[k] p.2)
      map := fun f => ModuleCat.ofHom (TensorProduct.map f.1.hom f.2.hom)
      map_id := fun p => ModuleCat.hom_ext (TensorProduct.ext' fun x y => rfl)
      map_comp := fun f g => ModuleCat.hom_ext (TensorProduct.ext' fun x y => rfl) }
  refine ⟨B, ?_, ?_⟩
  · intro Y
    let F := Prod.sectL (ModuleCat k) Y ⋙ B
    let : F.Additive := { map_add := fun {X Z} {f g} => ModuleCat.hom_ext (TensorProduct.ext'
      fun x y => TensorProduct.add_tmul (f.hom x) (g.hom x) y) }
    refine ⟨(exact_of_all_projective F).2, ?_⟩
    constructor
    intro X Z f r
    exact ModuleCat.hom_ext (TensorProduct.ext' fun x y => (TensorProduct.smul_tmul' r (f.hom x) y).symm)
  · intro X
    let F := Prod.sectR X (ModuleCat k) ⋙ B
    let : F.Additive := { map_add := fun {Y Z} {f g} => ModuleCat.hom_ext (TensorProduct.ext'
      fun x y => TensorProduct.tmul_add x (f.hom y) (g.hom y)) }
    refine ⟨(exact_of_all_projective F).2, ?_⟩
    constructor
    intro Y Z f r
    exact ModuleCat.hom_ext (TensorProduct.ext' fun (x : X) (y : Y) => TensorProduct.tmul_smul (R := k) r x (f.hom y))

/-- A projective represents a right exact linear functor on this category. -/
def projectiveHom (k : Type*) [Field k] {A : Type*} [Category.{v} A] [Abelian A]
    [Linear k A] (X : A) [Projective X] : RightExactLinearFunctor k A (ModuleCat.{v} k) :=
  ⟨(linearCoyoneda k A).obj (op X), linearCoyoneda_preservesFiniteColimits_of_projective k X,
    inferInstanceAs (((linearCoyoneda k A).obj (op X)).Linear k)⟩

/-- The two-variable linear representable of a projective pair. -/
def homTensor (k : Type*) [Field k] {A B : Type*} [Category.{v} A] [Category.{v} B]
    [Abelian A] [Abelian B] [Linear k A] [Linear k B] (P : A) (Q : B)
    [Projective P] [Projective Q] : RightExactBilinearFunctor k A B (ModuleCat.{v} k) :=
  (vectorTensor k).precompose (projectiveHom k P) (projectiveHom k Q)

end DeligneTensorProduct
end CatLib
