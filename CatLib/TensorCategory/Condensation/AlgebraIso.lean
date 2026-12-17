/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:10:50 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralBaseChange
public import CatLib.TensorCategory.Condensation.BraidedBaseChange

/-! # Tensor equivalence of module categories along an isomorphism of commutative algebras -/

@[expose] public section
noncomputable section

namespace CatLib.RightModules
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The ambient braiding supplies the central structure of every commutative algebra. -/
@[instance_reducible] def braidedCentralMonObj (A : Mon C) [IsCommMonObj A.X] : CentralMonObj A.X where
  half := ((Center.ofBraided C).obj A.X).2
  one X := by
    change η[A.X] ▷ X ≫ (β_ A.X X).hom = _
    rw [braiding_naturality_left, braiding_tensorUnit_left]
  mul X := by
    change μ[A.X] ▷ X ≫ (β_ A.X X).hom = _
    rw [braiding_naturality_left, braiding_tensor_left_hom]
    rfl
  comm := IsCommMonObj.mul_comm A.X

variable {A B : Mon C} [IsCommMonObj A.X] [IsCommMonObj B.X] (e : A ≅ B)
local instance : CentralMonObj A.X := braidedCentralMonObj A
local instance : CentralMonObj B.X := braidedCentralMonObj B

/-- Change scalars between two isomorphic commutative algebra objects. -/
def scalarIsoChange : CentralMonObj.BaseChange (𝟭 C) A B where
  algebra := e.symm ≪≫ (Functor.mapMonIdIso (C := C)).symm.app A
  central X := by
    change (β_ B.X X).hom ≫ X ◁ (e.inv.hom ≫ _) ≫ 𝟙 _ =
      (e.inv.hom ≫ _) ▷ X ≫ 𝟙 _ ≫ (β_ A.X X).hom
    simp [braiding_naturality_left]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The generic central base change along the identity acts by restriction of scalars. -/
def scalarIsoComparison : (scalarIsoChange e).functor ≅ (restrictIsoEquivalence e.symm).functor :=
  NatIso.ofComponents (fun M => Monad.Algebra.isoMk (Iso.refl M.A) (by
    change 𝟙 M.A ▷ B.X ≫ (M.A ◁ e.inv.hom ≫ M.a) =
      (M.A ◁ (e.inv.hom ≫ 𝟙 A.X) ≫ 𝟙 (M.A ⊗ A.X) ≫ M.a) ≫ 𝟙 M.A
    simp))
    (fun f => Monad.Algebra.Hom.ext ((Category.comp_id f.f).trans (Category.id_comp f.f).symm))

/-- Restricting along an isomorphism of commutative algebras preserves the balanced tensor. -/
instance restrictIsoEquivalence_monoidal : (restrictIsoEquivalence e).functor.Monoidal := by
  letI : (scalarIsoChange e.symm).functor.Monoidal := CentralMonObj.BaseChange.monoidal _
  exact Functor.Monoidal.transport (scalarIsoComparison e.symm)

instance (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    (restrictIsoEquivalence e).functor.Linear k where
  map_smul _ _ := Monad.Algebra.Hom.ext rfl

/-- Scalar change also respects the tensor product defined by the inverse crossing. -/
@[instance_reducible] def restrictIsoEquivalenceNegativeMonoidal :
    letI := negativeMonoidal B.X
    letI := negativeMonoidal A.X
    (restrictIsoEquivalence e).functor.Monoidal := by
  let a := commutative_reverse A.X
  let b := commutative_reverse B.X
  letI := reverseBraiding C
  letI := a
  letI := b
  exact restrictIsoEquivalence_monoidal e

end CatLib.RightModules
