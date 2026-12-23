/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:18:56 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.WindingCentral
public import CatLib.HopfAlgebra.HigherIndicators.PowerCoproduct

/-! # Contracting coprime winding powers against a cocommutative functional -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open Sweedler WithConv Module
open scoped Fin.NatCast
set_option backward.isDefEq.respectTransparency false

open Coalgebra HopfAlgebra IntegralPairing QuantumDouble Words
open scoped TensorProduct

theorem winding_contract {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
    {m r : ℕ} [NeZero m] (h : Nat.Coprime r m) {x : H} (hx : Cocomm k x)
    (f : H →ₗ[k] k) (hf : ∀ a b, f (a*b) = f (b*a)) :
    TensorProduct.lid k H (f.rTensor H (comul (R := k) (Sweedler.power k (winding h) x))) =
    TensorProduct.rid k H (f.lTensor H (comul (R := k) (Sweedler.power k (winding h) x))) := by
  obtain ⟨l, hl⟩ := (winding h).surjective 1
  refine hx.contract _ l.val ?_ f hf
  intro i
  change (i + (l.val : Fin m)) * (r : Fin m) = i * (r : Fin m) + 1
  change l * (r : Fin m) = 1 at hl
  simp [add_mul, hl]

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
attribute [local instance] dualHopfAlgebra

theorem dual_cocomm_iff (f : D) :
    Cocomm k f ↔ ∀ a b, f.ofConv (a*b) = f.ofConv (b*a) := by
  have e (t : (D) ⊗[k] (D)) (a b : H) :
      dualPair k H (TensorProduct.comm k (D) (D) t) (a ⊗ₜ[k] b) =
        dualPair k H t (b ⊗ₜ[k] a) := by
    induction t with
    | tmul x y => rw [TensorProduct.comm_tmul, dualPair_tmul, dualPair_tmul, mul_comm]
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy,
        map_add, LinearMap.add_apply]
  constructor
  · intro h a b
    have w := e (comul (R := k) f) a b
    unfold Cocomm at h
    rwa [h, dual_comul, dualComul_apply, dualComul_apply] at w
  · intro h
    apply (dualPair k H).injective
    apply TensorProduct.ext'
    intro a b
    rw [e, dual_comul, dualComul_apply, dualComul_apply, h]

/-- KSZ Proposition 2.2 in terms of both coproducts. -/
theorem contract_cocomm {m r : ℕ} [NeZero m] (h : Nat.Coprime r m)
    {x : H} (hx : Cocomm k x) {f : D} (hf : Cocomm k f) :
    TensorProduct.lid k H
        (f.ofConv.rTensor H (comul (R := k) (Sweedler.power k (winding h) x))) =
    TensorProduct.rid k H
        (f.ofConv.lTensor H (comul (R := k) (Sweedler.power k (winding h) x))) :=
  winding_contract h hx _ ((dual_cocomm_iff _).mp hf)

end CatLib.HigherIndicator
