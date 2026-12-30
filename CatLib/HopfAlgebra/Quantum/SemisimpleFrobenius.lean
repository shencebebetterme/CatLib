/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:50:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.FrobeniusOrder
public import CatLib.HopfAlgebra.Quantum.FrobeniusExact
public import CatLib.HopfAlgebra.Quantum.FrobeniusFaithful

/-! # The normal small quantum group at a semisimple Frobenius order

The Serre presentation identifies the Lie algebra of primitives
of the period quotient with the classical Lie algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.CartanDatum
open Lusztig Hopf HopfAlgebra
open scoped Pointwise TensorProduct

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] {C : CartanDatum I}
    {q : kˣ} {l : ℕ} (hc : C.IsFiniteType) (hn : C.IsNormalized)
    (odd : Odd l) (hl : 1 < l) (hg : C.HasFactorG2 → ¬ 3 ∣ l) (hq : IsPrimitiveRoot q l)

local notation "D" => frobeniusDatum hc hn odd hl hg hq
local notation "S" => Specialized D
local notation "F" => frobeniusProjection D odd hl (hc.primitive_param hn odd hg hq)

/-- The ordinary image is normal. The kernel of the period projection
is generated on either side by the small augmentation ideal. -/
theorem small_normal_and_kernel :
    IsHopfSubalgebra (small D) ∧
    (∀ x y : S, y ∈ small D → adjoint k x y ∈ small D ∧ adjointRight k x y ∈ small D) ∧
    Function.Surjective F ∧
    LinearMap.ker (F).toLinearMap = (⊤ : Submodule k S) * smallPlus D ∧
    LinearMap.ker (F).toLinearMap = smallPlus D * (⊤ : Submodule k S) ∧
    ∀ x : S, Algebra.TensorProduct.map (AlgHom.id k S) (F).toAlgHom (Coalgebra.comul x) =
      x ⊗ₜ[k] 1 ↔ x ∈ small D := by
  have hp : ∀ i, IsPrimitiveRoot ((D).param i) l := hc.primitive_param hn odd hg hq
  have he : ∀ i j, i ≠ j → (D).mult i j < l := hc.edge_lt odd hl hg
  have left : LinearMap.ker (F).toLinearMap = (⊤ : Submodule k S) * smallPlus D := by
    ext x
    change (F) x = 0 ↔ _
    refine (frobeniusProjection_eq_zero D odd hl hp x).trans ?_
    rw [← periodIdeal_one, ← reduce_eq_zero]
    exact reduce_one_eq_zero_iff_left D odd hl hp he x
  exact ⟨small_hopf D, fun x _ hy => small_normal D odd hl hp he x hy,
    frobeniusProjection_surjective D odd hl hp, left,
    left.trans (smallPlus_commute D odd hl hp he), frobeniusProjection_coinvariant_iff D odd hl hp he⟩

variable [DecidableEq I]
local notation "pr" => hc.primitive_param hn odd hg hq
local notation "bij" => serreComparison_bijective D odd hl pr hc (hc.edge_lt odd hl hg)

/-- Quantum Frobenius at a normalized finite Cartan datum. -/
def quantumFrobenius : S →ₐc[k] UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.A) :=
  frobeniusClassical D odd hl pr bij

local notation "Fr" => quantumFrobenius hc hn odd hl hg hq

theorem quantumFrobenius_torus (i : I) : Fr (specialize D (Lusztig.torus D i)) = 1 :=
  frobeniusClassical_torus D odd hl pr bij i

/-- Both signs, including the divided power of order zero. -/
theorem quantumFrobenius_dp (s : Half) (i : I) (n : ℕ) :
    Fr (dp D s i n) = if l ∣ n then ((n/l).factorial : k)⁻¹ •
      (UniversalEnvelopingAlgebra.ι k
        (match s with | .pos => Serre.genE k C.A i | .neg => Serre.genF k C.A i)) ^ (n/l)
      else 0 :=
  frobeniusClassical_dp D odd hl pr bij s i n

/-- Exactness for the classical target. The right coinvariants are the
small quantum group, normal under both adjoint actions. The linear kernel
is generated on either side by the small augmentation ideal. -/
theorem quantumFrobenius_exact :
    IsHopfSubalgebra (small D) ∧
    (∀ x y : S, y ∈ small D → adjoint k x y ∈ small D ∧ adjointRight k x y ∈ small D) ∧
    Function.Surjective Fr ∧
    LinearMap.ker (Fr).toLinearMap = (⊤ : Submodule k S) * smallPlus D ∧
    LinearMap.ker (Fr).toLinearMap = smallPlus D * (⊤ : Submodule k S) ∧
    (∀ x : S, Fr x = 0 ↔
      x ∈ TwoSidedIdeal.span {y : S | y ∈ small D ∧ Coalgebra.counit (R := k) y = 0}) ∧
    ∀ x : S, Algebra.TensorProduct.map (AlgHom.id k S) (Fr).toAlgHom (Coalgebra.comul x) =
      x ⊗ₜ[k] 1 ↔ x ∈ small D := by
  obtain ⟨h,n,_,left,right,coin⟩ := small_normal_and_kernel hc hn odd hl hg hq
  have e := frobeniusClassical_ker D odd hl pr bij
  refine ⟨h,n,frobeniusClassical_surjective D odd hl pr bij,e.trans left,e.trans right,
    fun x => ?_,fun x => (frobeniusClassical_coinvariant_iff D odd hl pr bij x).trans (coin x)⟩
  change x ∈ LinearMap.ker (frobeniusClassical D odd hl pr bij).toLinearMap ↔ _
  rw [e]
  exact frobeniusProjection_eq_zero D odd hl pr x

end CatLib.QuantumGroup.CartanDatum
