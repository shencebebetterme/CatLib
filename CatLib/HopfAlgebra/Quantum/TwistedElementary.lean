/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:23:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.PairedSimplicity
public import CatLib.HopfAlgebra.Quantum.TwistedDetection
public import CatLib.RepresentationTheory.SmallDegree

/-! # Twisted grouplikes in prime quasi-exponent -/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra QuasiExponent Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

namespace TwistedBy

omit [FiniteDimensional k H] [FiniteDimensional k V] in
def action (ρ : H →ₐ[k] End k V) :
    letI := hopfAlgebra hJ
    GroupLike k (TwistedBy J) →* End k V := by
  let := hopfAlgebra hJ
  exact (show TwistedBy J →* End k V from ρ.toMonoidHom).comp (GroupLike.valMonoidHom k _)

variable [CharZero k] [IsAlgClosed k]

/-- A small nontrivial representation of a simple Hopf algebra suffices. -/
theorem elementary {p : ℕ} (hp : p.Prime) (exp : qexp k H ∣ p)
    (simple : ∀ {L : Type u} [Ring L] [HopfAlgebra k L] (f : H →ₐc[k] L),
      f.toAlgHom ≠ (Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H) → Function.Injective f)
    (ρ : H →ₐ[k] End k V) (nontriv : ρ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H))
    (small : finrank k V < p) :
    letI := hopfAlgebra hJ
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧ ∀ g : GroupLike k (TwistedBy J), g ^ p = 1 := by
  let := hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  have : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
  have pow (g : GroupLike k (TwistedBy J)) : g ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((Monoid.order_dvd_exponent g).trans
      ((twist_group_dvd hJ).trans exp))
  refine ⟨SmallDegree.commutative (action hJ ρ) hp pow small ?_,pow⟩
  intro g hg
  exact GroupLike.val_injective (detects hJ simple ρ nontriv (g := g.val)
    g.isGroupLikeElem_val hg)

end TwistedBy
namespace QuantumGroup.Borel

variable [CharZero k] [IsAlgClosed k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Datum k ι} {π : U D →ₐc[k] H}
    {P N : Type*} [Ring P] [HopfAlgebra k P] [Ring N] [HopfAlgebra k N]
    [FiniteDimensional k P] [FiniteDimensional k N]

/-- Etingof–Gelaki Theorem 5.3 with the small quantum representation as input. -/
theorem elementary (pos : Side π true P) (neg : Side π false N)
    (ep : N ≃ₐ[k] WithConv (P →ₗ[k] k)) (en : P ≃ₐ[k] WithConv (N →ₗ[k] k))
    {p : ℕ} (hp : p.Prime) (hq : IsPrimitiveRoot D.q p) (hd : ∀ i, (D.d i).Coprime p)
    (det : p.Coprime D.A.det.natAbs) (odd : Odd p)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^p = 1)
    (ρ : H →ₐ[k] End k V) (nontriv : ρ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H))
    (small : finrank k V < p) :
    letI := TwistedBy.hopfAlgebra hJ
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧ ∀ g : GroupLike k (TwistedBy J), g ^ p = 1 := by
  apply TwistedBy.elementary hJ hp ((qexp_iff π surj _).mpr powK) _ ρ nontriv small
  exact fun f h => simple_paired pos neg ep en hq hd det odd hp.one_lt surj fin conn powK f h

end QuantumGroup.Borel
end CatLib
