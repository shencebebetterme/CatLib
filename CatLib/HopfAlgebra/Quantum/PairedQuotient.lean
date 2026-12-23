/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:38:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.CanonicalBorel
public import CatLib.HopfAlgebra.Quantum.TwistedRank
public import CatLib.HopfAlgebra.SkewPairing

/-! # Simplicity and twisted grouplikes from the canonical Borel pairing -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel.Canonical
open Module HopfAlgebra Coalgebra WithConv SkewGeneration TriangularDecomposition CoradicalGenerators
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}
    {D : Datum k ι} (π : U D →ₐc[k] H)
local notation "Γ" => GroupLike k H

variable [IsAlgClosed k] [FiniteDimensional k H] [Fintype ι] [DecidableEq ι]

/-- Perfect pairing of the canonical negative and positive halves. The
coproduct on the negative half enters in reverse order. -/
def Paired : Prop :=
  ∃ e : algebra π false ≃ₐ[k] WithConv (algebra π true →ₗ[k] k), SkewPairing.Skew e

variable (pair : Paired π) {l : ℕ} (hq : IsPrimitiveRoot D.q l)
    (hd : ∀ i, (D.d i).Coprime l) (det : l.Coprime D.A.det.natAbs) (odd : Odd l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)

include pair hq hd det odd surj fin conn powK

/-- Etingof–Gelaki Theorem 5.1 for finite quotients admitting the Borel pairing. -/
theorem simple (hl : 1 < l) {L : Type u} [Ring L] [HopfAlgebra k L] (f : H →ₐc[k] L)
    (h : f.toAlgHom ≠ (Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H)) :
    Function.Injective f := by
  obtain ⟨e,he⟩ := pair
  let t := SkewPairing.opposite e he
  have hw (i : ι) := (diagonal_primitive D hq odd i (hd i)).ne_one hl
  exact simple_paired (side π true false hw t) (side π false true hw e) e t
    hq hd det odd hl surj fin conn powK f h

variable [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (hl : l.Prime) (ρ : H →ₐ[k] End k V)
    (nontriv : ρ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H))
    (small : finrank k V < l) {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

include hl nontriv small

theorem elementary :
    letI := TwistedBy.hopfAlgebra hJ
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧ ∀ g : GroupLike k (TwistedBy J), g ^ l = 1 :=
  TwistedBy.elementary hJ hl ((qexp_iff π surj _).mpr powK)
    (fun f h => simple π pair hq hd det odd surj fin conn powK hl.one_lt f h) ρ nontriv small

theorem rank_bounds :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
    Group.rank (GroupLike k (TwistedBy J)) ≤ finrank k V - 1 ∧
    (∀ b : V →ₗ[k] V →ₗ[k] k, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) →
      (∀ (a : H) x y, b (ρ a x) y = b x (ρ (antipode k a) y)) →
      Group.rank (GroupLike k (TwistedBy J)) ≤ finrank k V / 2) := by
  obtain ⟨e,he⟩ := pair
  let t := SkewPairing.opposite e he
  have hw (i : ι) := (diagonal_primitive D hq odd i (hd i)).ne_one hl.one_lt
  exact Borel.rank_bounds ρ hJ (side π true false hw t) (side π false true hw e) e t
    hl hq hd det odd surj fin conn powK nontriv small

end CatLib.QuantumGroup.Borel.Canonical
