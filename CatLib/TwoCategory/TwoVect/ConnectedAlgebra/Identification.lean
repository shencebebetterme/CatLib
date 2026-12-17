/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:32:44 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Enveloping
public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Reindex

/-! # The separable enveloping presentation really is multiplication

We compare the two products on exterior pairs and then use full
faithfulness of Deligne restriction to identify the 1-cells globally.
The comparison uses an equivalence of the two linear source categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.Enveloping
open CategoryTheory MonoidalCategory MonoidalOpposite InternalHochschild
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [MultifusionCategory k C]
attribute [local instance] MultifusionCategory.reverseTensor DeligneTensorProduct.multifusionProductCategory
local notation "E" => DeligneTensorProduct.FusionProduct k C Cᴹᵒᵖ
local notation "J" => (DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ).tensor.obj

open Functor
local notation "S" => DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ

/-- Compare with any linear map out of a Deligne square whose restriction
is tensor product. This is an isomorphism on the entire source. -/
def identify {Q : Type (u+1)} [Category.{u} Q] [Abelian Q] [Linear k Q]
    (T : DeligneTensorProduct.{u,u+1} k C C Q) (m : RightExactLinearFunctor k Q C)
    (e : T.tensor.obj ⋙ m.obj ≅ MonoidalCategory.tensor C) :
    (multiplication k C).obj.toFunctor ≅
      ((S).removeReverseEquivalence T).functor ⋙ m.obj := by
  let F := (S).removeReverse T
  let H : RightExactLinearFunctor k E C :=
    ⟨(multiplication k C).obj.toFunctor, (multiplication k C).property⟩
  let G : RightExactLinearFunctor k E C :=
    ⟨F.obj ⋙ m.obj, rightExactLinear_comp k C F.property m.property⟩
  apply (S).isoOfRestriction H G
  exact pureIso k C ≪≫ (isoWhiskerLeft ((𝟭 C).prod (unmopEquiv C).functor) e).symm ≪≫
    (isoWhiskerRight ((S).removeReverseIso T) m.obj).symm

/-- The adjunction constructed by `separable` is for the multiplication
of the 2Vect algebra attached to the original multifusion category. -/
def ofMultifusionIso :
    (multiplication k C).obj.toFunctor ≅
      ((S).removeReverseEquivalence
        (deligne (TwoVect.ofMultifusion k C) (TwoVect.ofMultifusion k C))).functor ⋙
        (AlgebraObject.ofMultifusion k C).algebra.mul.obj :=
  identify k C _ (AlgebraObject.ofMultifusion k C).algebra.mul
    (liftedMulIso (LinearMonoidal.ofMultifusion k C).base)

end CatLib.TwoCategory.TwoVect.Enveloping

namespace CatLib.TwoCategory.TwoVect.AlgebraObject
open CategoryTheory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (A : AlgebraObject k)
  [RigidCategory A.toMonoidal.base.carrier]
attribute [local instance] MultifusionCategory.reverseTensor DeligneTensorProduct.multifusionProductCategory
local notation "C" => A.toMonoidal.base.carrier

/-- An algebra with duals determines the multifusion structure used by
the enveloping construction. The monoidal product is the given one. -/
@[instance_reducible] def inducedMultifusion : MultifusionCategory k C := by
  let := A.toMonoidal.isMultifusion
  exact MultifusionCategory.ofExisting k C

/-- Identify the given multiplication, including its value on general
Deligne objects, with the orbit map for the enveloping category. -/
def envelopingIso :
    letI := A.inducedMultifusion
    (Enveloping.multiplication k C).obj.toFunctor ≅
      ((DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ).removeReverseEquivalence
        (deligne A.base A.base)).functor ⋙ A.algebra.mul.obj := by
  letI := A.inducedMultifusion
  exact Enveloping.identify k C (deligne A.base A.base) A.algebra.mul
    (Iso.refl (MonoidalCategory.tensor C))

/-- Every algebra with duals has a separable multiplication in the
enveloping presentation identified by `envelopingIso`. -/
def separableMultiplication [CharZero k] :
    letI := A.inducedMultifusion
    SeparableAdjunction (Enveloping.multiplication k C)
      (ModCat.rightAdjointData (Enveloping.multiplication k C)).1 := by
  letI := A.inducedMultifusion
  exact Enveloping.separable k C

end CatLib.TwoCategory.TwoVect.AlgebraObject
