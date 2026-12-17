/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:46:31 +08:00
-/
module

public import CatLib.TensorCategory.DualPresentation
public import CatLib.CategoryTheory.Abelian.DelignePresentation
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Rigidity of the Deligne product (EGNO 4.6.1–2)

On exterior objects both dualities act componentwise. The contravariant
extension sends a cokernel presentation to the kernel of the dual arrow.
This gives actual evaluation and coevaluation maps for every object,
without assuming semisimplicity or enough projectives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
universe v l

namespace DeligneTensorProduct

section Pairing
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The componentwise pairing in the ordinary cartesian product of categories. -/
@[instance_reducible] def pairExactPairing (x y : C × D)
    [ExactPairing x.1 y.1] [ExactPairing x.2 y.2] : ExactPairing x y where
  coevaluation' := (η_ x.1 y.1) ×ₘ (η_ x.2 y.2)
  evaluation' := (ε_ x.1 y.1) ×ₘ (ε_ x.2 y.2)
  evaluation_coevaluation' := Prod.ext (ExactPairing.evaluation_coevaluation x.1 y.1)
    (ExactPairing.evaluation_coevaluation x.2 y.2)
  coevaluation_evaluation' := Prod.ext (ExactPairing.coevaluation_evaluation x.1 y.1)
    (ExactPairing.coevaluation_evaluation x.2 y.2)

end Pairing

variable {k : Type l} [Field k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {P : Type (max (v+1) l)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D P)
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
    [MonoidalCategory D] [MonoidalPreadditive D] [RigidCategory D]


local notation "J" => T.tensor.obj

section Rigid
variable [IsMultitensorCategory k C] [IsMultitensorCategory k D]

/-- Right and left duals of an exterior pair are the pairs of respective duals. -/
theorem exterior_duals (x : C × D) :
    letI := T.productMonoidal
    Nonempty (HasRightDual ((J).obj x)) ∧ Nonempty (HasLeftDual ((J).obj x)) := by
  let := T.productMonoidal
  let := T.productExteriorMonoidal
  let r : C × D := (x.1ᘁ,x.2ᘁ)
  let l : C × D := (ᘁx.1,ᘁx.2)
  let := pairExactPairing x r
  let := pairExactPairing l x
  exact ⟨⟨{ rightDual := (J).obj r, exact := mapExactPairing (J) x r }⟩,
    ⟨{ leftDual := (J).obj l, exact := mapExactPairing (J) l x }⟩⟩

variable [LocallyFinite k P] (c : IsSplit k C)

include c in
/-- Duality for an arbitrary object of the Deligne product. -/
theorem product_duals (Z : P) :
    letI := T.productMonoidal
    Nonempty (HasRightDual Z) ∧ Nonempty (HasLeftDual Z) := by
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productMultiring c
  obtain ⟨x,y,f,p,epi,h,⟨hp⟩⟩ := T.exists_exterior_presentation Z
  obtain ⟨⟨rx⟩,⟨lx⟩⟩ := T.exterior_duals x
  obtain ⟨⟨ry⟩,⟨ly⟩⟩ := T.exterior_duals y
  exact ⟨MultiringCategory.rightDual_of_presentation k f p h hp,
    MultiringCategory.leftDual_of_presentation k f p h hp⟩

/-- The product is rigid, with no semisimplicity assumption. -/
@[instance_reducible] def productRigid (c : IsSplit k C) :
    letI := T.productMonoidal
    RigidCategory P := by
  letI := T.productMonoidal
  exact { rightDual := fun Z => Classical.choice (T.product_duals c Z).1
          leftDual := fun Z => Classical.choice (T.product_duals c Z).2 }

/-- EGNO 4.6.2, multitensor case. -/
theorem productMultitensor :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    letI := T.productRigid c
    IsMultitensorCategory k P := by
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productRigid c
  let := T.productMonoidalLinear
  exact {}

end Rigid

/-- EGNO 4.6.2, tensor case. -/
theorem productTensor [LocallyFinite k P] [IsTensorCategory k C] [IsTensorCategory k D]
    (c : IsSplit k C) :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    letI := T.productRigid c
    IsTensorCategory k P := by
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productRigid c
  let := T.productMultitensor c
  exact ⟨T.productUnit_scalars⟩

end DeligneTensorProduct
end CatLib
