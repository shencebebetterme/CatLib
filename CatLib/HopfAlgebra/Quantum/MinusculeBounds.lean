/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:21:41 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LowestBounds
public import CatLib.HopfAlgebra.Quantum.MinusculeForm

/-! # Bounds on twisted grouplikes from minuscule orbits -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel.Canonical
open Module HopfAlgebra Coalgebra WithConv SkewGeneration TriangularDecomposition CoradicalGenerators
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} {H : Type} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type}
    {D : Datum k ι} (π : U D →ₐc[k] H)
variable [IsAlgClosed k] [FiniteDimensional k H] [Fintype ι] [DecidableEq ι]
    (pair : Paired π) {l : ℕ} (hq : IsPrimitiveRoot D.q l)
    (hd : ∀ i, (D.d i).Coprime l) (det : l.Coprime D.A.det.natAbs) (odd : Odd l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    (large : (BialgHom.id k H).toAlgHom ≠ (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))

variable [CharZero k] {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

include hJ pair hq hd det odd surj fin conn powK large

theorem minuscule_bounds (hl : l.Prime) {Ω : Type} [Fintype Ω] (o : MinusculeOrbit D.A Ω)
    (a : Ω) (low : ∀ i, o.label a i ≤ 0) (edge : ∃ i, o.label a i = -1)
    (connected : ∀ p : Ω → Prop, p a → (∀ i b, p b → p (o.reflect i b)) → ∀ b, p b)
    (small : Fintype.card Ω < l) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧
    (∀ g : GroupLike k (TwistedBy J), g ^ l = 1) ∧
    Group.rank (GroupLike k (TwistedBy J)) ≤ Fintype.card Ω - 1 ∧
    (∀ s : Ω → Ω, (∀ b, o.label (s b) = -o.label b) →
      Group.rank (GroupLike k (TwistedBy J)) ≤ Fintype.card Ω / 2) := by
  classical
  let w := fun i => D.param i ^ o.label a i
  have period (i : ι) : w i ^ l = 1 := by
    have h : IsPrimitiveRoot (D.param i) l := hq.pow_of_coprime _ (hd i)
    unfold w
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,h.pow_eq_one,one_zpow]
  have hA : D.A.det ≠ 0 := by
    intro e
    rw [e,Int.natAbs_zero,Nat.coprime_zero_right] at det
    exact hl.ne_one det
  have step := lowest_bounds π pair hq hd det odd surj fin conn powK large (o.action D)
    hJ hl (Pi.basisFun k Ω a) (LinearMap.proj a) w period
    (by
      intro i y
      rw [LinearMap.proj_apply,E,o.action_gen,MinusculeOrbit.generator,o.step_at,ite_eq_right]
      have := low i
      omega)
    (by
      intro i
      rw [F,o.action_gen,MinusculeOrbit.generator,o.step_basis,ite_eq_right]
      have := low i
      omega)
    (by
      intro i
      rw [K,o.action_gen,MinusculeOrbit.generator,o.diagonal_basis]
      rfl)
    (o.ordinary_cyclic D a connected) (o.ordinary_separates D a connected)
    (by
      obtain ⟨i,hi⟩ := edge
      refine ⟨i,fun e => (Pi.basisFun k Ω).ne_zero (o.reflect i a) ?_⟩
      have t := congrArg (fun f : End k (Ω → k) => f (Pi.basisFun k Ω a)) e
      dsimp at t
      rw [E,o.action_gen,MinusculeOrbit.generator,o.step_basis,ite_eq_left hi] at t
      exact t)
    (by simpa using small)
  rw [finrank_pi] at step
  refine ⟨step.1,step.2.1,step.2.2.1,fun s opp => ?_⟩
  obtain ⟨b,nd,inv⟩ := o.exists_invariant D hA a connected s opp
  exact step.2.2.2 b nd inv

end CatLib.QuantumGroup.Borel.Canonical
