/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:02:05 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Maximal
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Regular

/-! # The central Hopf subalgebra supplied by the left center -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Coalgebra FiniteModuleRep
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance centerIndexFusion : FusionCategory k (C) := semisimpleFusion k H
variable (X : FiniteModuleRep k H)
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "E" => image k (S)
local notation "P" => tensorPowerObject X
local notation "Γ" => scalars k X
local notation "J" => groupLikeSubgroupMap k (E) (Γ)

theorem leftKernel_le_center : leftKernel X ≤ leftCenter X := by
  apply leftKernel.antitone
  rw [← powerClasses.property_eq k]
  exact (S).isTensor.tensor (mem k X) ((S).rightDual_mem (mem k X))

/-- The quotient of the left center by L is exactly its image in H//L.
An element mapping to zero already factors there by one element of L⁺. -/
theorem center_kernel {a : H} (ha : a ∈ leftCenter X) :
    (Q) a = 0 ↔ ∃ (x b : H), x ∈ leftCenter X ∧ b ∈ leftKernel X ∧
      counit (R := k) b = 0 ∧ a = x * b := by
  constructor
  · intro h
    let e := leftKernel.projector (S)
    have he : e ∈ leftKernel X := leftKernel.projector_mem _ (mem k X)
    refine ⟨a,1 - e,ha,(leftKernel X).sub_mem (one_mem _) he,?_,?_⟩
    · rw [map_sub,Bialgebra.counit_one,leftKernel.counit_projector,sub_self]
    · rw [mul_sub,mul_one,(quotient_zero k X _).mp h,sub_zero]
  rintro ⟨x,b,_,hb,z,w⟩
  exact (quotient_augmentation k X _).mpr ⟨x,b,hb,z,w⟩

theorem scalar_algebra_central (x : MonoidAlgebra k (Γ)) (a : E) :
    Commute ((J) x) a := by
  let := finite_groupLike k (E)
  let := Fintype.ofFinite (Γ)
  let b := MonoidAlgebra.basis (Γ) k
  change (J) x * a = a * (J) x
  rw [← b.sum_repr x,map_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_smul,scalar_basis,smul_mul_assoc,mul_smul_comm,(scalar_central k X g a).eq]

variable [Nontrivial X.V] [CharZero k]
/-- The corrected index assertion in Theorem 5.11 holds for the quotient
of the left center, even for a reducible nonzero module. The homomorphism
is an embedding of Hopf algebras, and its range is central. -/
theorem center_index
    (comm : ∀ i j : SimpleClass (C), fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) :
    IsCyclic (Γ) ∧ Nat.card (Γ) = tensorIndex k X ∧
    Function.Injective (J) ∧ (∀ x a, Commute ((J) x) a) ∧
      centerImage k X = (J).toAlgHom.range := by
  have h := index k X
  exact ⟨h.1,h.2.1,groupLikeSubgroupMap_injective k (E) (Γ),
    scalar_algebra_central k X,centerImage_eq k X comm⟩

/-- For a simple module the range is the largest central Hopf subalgebra.
Even the image of any central bialgebra morphism is contained in it. -/
theorem center_largest [Simple X]
    (comm : ∀ i j : SimpleClass (C), fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) {K : Type*} [Ring K] [Bialgebra k K]
    (j : K →ₐc[k] (E)) (central : ∀ x a, Commute (j x) a) :
    j.toAlgHom.range ≤ centerImage k X := by
  rw [centerImage_eq k X comm]
  rintro _ ⟨x,rfl⟩
  exact central_maximal k X j central x

end CatLib.HopfImage
