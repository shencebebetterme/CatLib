/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:19:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.HopfAlgebra.QuantumDouble.IntegralContraction
public import CatLib.HopfAlgebra.IntegralPairingNakayama

/-!
# Duality for the cyclic integral identity

The evaluation map identifies a left integral of H with a left integral of
the bidual. Pairing with two functionals turns the Nakayama identity for
the ordinary Hopf dual into the tensor identity of EGNO 7.18.14.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module Coalgebra HopfAlgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
attribute [local instance] dualHopfAlgebra
local instance dualFinite : FiniteDimensional k D :=
  Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm

/-- Evaluation at a left integral is an integral functional on the dual. -/
theorem bidual_leftIntegral {I : H} (hI : I ∈ leftIntegrals (Bialgebra.counitAlgHom k H)) :
    bidual k H I ∈ leftIntegrals (dualCounit k D) := by
  intro a
  obtain ⟨x, rfl⟩ := (bidual k H).surjective a
  rw [← bidual_mul, hI x, map_smul, dualCounit_apply, bidual_apply, LinearMap.convOne_apply,
    Algebra.algebraMap_self_apply]
  rfl

/-- Tensor equality is detected by the Nakayama identity for evaluation at I. -/
theorem rotation_of_nakayama (I : H)
    (nak : ∀ f g : D, (bidual k H I).ofConv (g * antipode k (antipode k f)) =
      (bidual k H I).ofConv (f * g)) :
    comul (R := k) I = integralRotation k H (comul (R := k) I) := by
  have sep (x y : H) (h : ∀ f : Dual k H, f x = f y) : x = y :=
    (Module.evalEquiv k H).injective (LinearMap.ext h)
  apply FiniteDual.tensor_ext (fun f : Dual k H => f) (fun f : Dual k H => f) sep sep
  intro f g
  let a := toConv f
  let b := toConv g
  have rot (t : H ⊗[k] H) : FiniteDual.pair f g (integralRotation k H t) =
      FiniteDual.pair g (antipode k (antipode k a)).ofConv t := by
    induction t with
    | tmul x y => rw [integralRotation_tmul, FiniteDual.pair_tmul, FiniteDual.pair_tmul,
        mul_comm]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  rw [rot, pair_comul k H a b, pair_comul k H b (antipode k (antipode k a))]
  exact (nak a b).symm

/-- EGNO 7.18.14. If the ordinary dual is unimodular then the coproduct of
any left integral is invariant under the cyclic shift twisted by S². -/
theorem comul_leftIntegral (unimodular : HasCoincidentIntegrals (dualCounit k H))
    {I : H} (hI : I ∈ leftIntegrals (Bialgebra.counitAlgHom k H)) :
    comul (R := k) I = integralRotation k H (comul (R := k) I) := by
  obtain ⟨L, hl, nz⟩ := exists_dual_leftIntegral k H
  have hr : L ∈ rightIntegrals (dualCounit k H) := by
    rw [← show leftIntegrals (dualCounit k H) = rightIntegrals (dualCounit k H) from unimodular]
    exact hl
  exact rotation_of_nakayama k H I
    (nakayama_unimodular k D (I := L) hl hr nz (bidual_leftIntegral k H hI))

/-- The formula of Proposition 7.18.14 in an arbitrary finite presentation
of Δ(I), including presentations with redundant terms. -/
theorem comul_leftIntegral_repr (unimodular : HasCoincidentIntegrals (dualCounit k H))
    {I : H} (hI : I ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    {ι : Type*} (r : Coalgebra.Repr k I ι) :
    comul (R := k) I =
      ∑ i ∈ r.index, antipode k (antipode k (r.right i)) ⊗ₜ[k] r.left i := by
  refine (comul_leftIntegral k H unimodular hI).trans ?_
  rw [← r.eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

end CatLib.QuantumDouble
