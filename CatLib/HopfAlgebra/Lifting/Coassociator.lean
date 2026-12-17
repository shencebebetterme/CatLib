/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:04:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.IntegralSlice
public import CatLib.HopfAlgebra.IntegralPairingTrace

/-! # Contracting the associativity obstruction

Fixing the multiplication leaves a coproduct to deform. In a semisimple
algebra the associativity defect of this coproduct is an inner derivation
implemented by a three-tensor u. The pentagon says that the co-Hochschild
differential of u centralizes the fourfold diagonal action. A normalized
dual integral then contracts u modulo the threefold centralizer.

The tensor powers below are parenthesized to the left throughout.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module Coalgebra HopfAlgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {B : Type*} [AddCommGroup B] [Module R B]
local notation "A₂" => A ⊗[R] A
local notation "A₃" => (A₂) ⊗[R] A

/-- Apply a tentative coproduct to the last factor and reassociate. -/
def splitLast (d : A →ₗ[R] A₂) : B ⊗[R] A →ₗ[R] (B ⊗[R] A) ⊗[R] A :=
  (TensorProduct.assoc R B A A).symm.toLinearMap ∘ₗ d.lTensor B

/-- Prepend the unit to a two-tensor. -/
def prepend (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    A ⊗[R] A →ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ TensorProduct.mk R A _ 1

/-- Co-Hochschild differential in degree two. -/
def dTwo (d : A →ₗ[R] A₂) : A₂ →ₗ[R] A₃ :=
  prepend R A - d.rTensor A + splitLast d - (TensorProduct.mk R _ A).flip 1

/-- Co-Hochschild differential in degree three. -/
def dThree (d : A →ₗ[R] A₂) (u : A₃) : (A₃) ⊗[R] A :=
  (prepend R A).rTensor A u - (d.rTensor A).rTensor A u + (splitLast (B := A) d).rTensor A u -
    splitLast d u + u ⊗ₜ[R] 1

end

section
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "H₂" => H ⊗[k] H
local notation "H₃" => (H₂) ⊗[k] H
local notation "Δ" => comul (R := k) (A := H)
local notation "D₃" => diagonal (Bialgebra.comulAlgHom k H)

theorem slice_rTensor {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : Dual k H) (f : A →ₗ[k] B) (x : A ⊗[k] H) :
    slice φ (f.rTensor H x) = f (slice φ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul a h => simp

variable [FiniteDimensional k H] {L : WithConv (Dual k H)} (hL : L ∈ leftIntegrals (dualCounit k H))

include hL in
theorem slice_splitLast {A : Type*} [Ring A] [Algebra k A] (x : A ⊗[k] H) :
    slice L.ofConv (splitLast (Δ) x) = slice L.ofConv x ⊗ₜ[k] 1 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy,TensorProduct.add_tmul]
  | tmul a h =>
    let r := ℛ k h
    have e := congrArg (TensorProduct.mk k A H a) (contract_leftIntegral k H hL r)
    simp only [map_sum,map_smul,TensorProduct.mk_apply] at e
    simp only [splitLast, LinearMap.comp_apply, LinearMap.lTensor_tmul, ← r.eq,
      TensorProduct.tmul_sum, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
      slice_tmul, TensorProduct.smul_tmul']
    exact e

include hL in
/-- Homotopy identity at the degree of the associativity obstruction. -/
theorem slice_dThree (norm : L.ofConv 1 = 1) (u : H₃) :
    slice L.ofConv (dThree (Δ) u) = dTwo (Δ) (slice L.ofConv u) + u := by
  simp only [dThree,dTwo,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.flip_apply,
    TensorProduct.mk_apply,map_add,map_sub,slice_rTensor,slice_splitLast hL,slice_tmul,norm,one_smul]

variable [IsSemisimpleRing H]

/-- The obstruction is a co-Hochschild boundary modulo the centralizer.
Only existence of a normalized dual integral is used. -/
theorem obstruction_boundary (co : IsCosemisimpleCoalgebra k H) (u : H₃)
    (closed : ∀ x, Commute (dThree (Δ) u) (diagonal (D₃) x)) :
    ∃ v : H₂, ∀ x, Commute (u - dTwo (Δ) v) ((D₃) x) := by
  have nz := (larson_radford k H).mp ⟨inferInstance, co⟩
  let := ((semisimple_iff_trace_antipode_sq_ne_zero k H).mpr nz).2
  obtain ⟨f,hf,hn⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (dualCounit k H)
  have norm : f.ofConv 1 = 1 := hn
  refine ⟨-slice f.ofConv u, fun x => ?_⟩
  rw [map_neg, sub_neg_eq_add, add_comm, ← slice_dThree hf norm]
  exact slice_commute hf _ _ closed x

end
end CatLib.HopfLifting
