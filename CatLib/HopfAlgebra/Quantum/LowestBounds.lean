/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:15:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LowestDescent

/-! # Twisted grouplikes detected by a lowest weight module -/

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
variable [IsAlgClosed k] [FiniteDimensional k H] [Fintype ι] [DecidableEq ι]
    (pair : Paired π) {l : ℕ} (hq : IsPrimitiveRoot D.q l)
    (hd : ∀ i, (D.d i).Coprime l) (det : l.Coprime D.A.det.natAbs) (odd : Odd l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    (large : (BialgHom.id k H).toAlgHom ≠ (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))

include pair hq hd det odd surj fin conn powK large

variable [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : U D →ₐ[k] End k V) {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

include hJ in
theorem lowest_bounds (hl : l.Prime) (v : V) (f : V →ₗ[k] k)
    (w : ι → kˣ) (period : ∀ i, w i ^ l = 1)
    (raise : ∀ i y, f (ρ (E D i) y) = 0)
    (lower : ∀ i, ρ (F D i) v = 0)
    (weight : ∀ i, ρ (K D i) v = (w i : k) • v)
    (cyclic : ∀ y : V, ∃ a, ρ a v = y)
    (separates : ∀ y : V, (∀ a, f (ρ a y) = 0) → y = 0)
    (moves : ∃ i, ρ (E D i) ≠ 0) (small : finrank k V < l) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧
    (∀ g : GroupLike k (TwistedBy J), g ^ l = 1) ∧
    Group.rank (GroupLike k (TwistedBy J)) ≤ finrank k V - 1 ∧
    (∀ b : V →ₗ[k] V →ₗ[k] k, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) →
      (∀ (a : U D) x y, b (ρ a x) y = b x (ρ (antipode k a) y)) →
      Group.rank (GroupLike k (TwistedBy J)) ≤ finrank k V / 2) := by
  obtain ⟨σ,comp⟩ := lowest_descent π pair hq hd det odd surj fin conn powK large ρ
    hl.one_lt v f w period raise lower weight cyclic separates
  have ne : σ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H) := by
    intro eq
    obtain ⟨i,hi⟩ := moves
    apply hi
    rw [← comp,eq]
    change algebraMap k _ (counit (R:=k) (π (gen D (.E i)))) = 0
    rw [CoalgHomClass.counit_comp_apply,counit_gen]
    exact map_zero _
  obtain ⟨comm,pow⟩ := elementary π pair hq hd det odd surj fin conn powK hl σ ne small hJ
  obtain ⟨a,b⟩ := rank_bounds π pair hq hd det odd surj fin conn powK hl σ ne small hJ
  refine ⟨comm,pow,a,fun form nd inv => b form nd ?_⟩
  intro z x y
  obtain ⟨t,rfl⟩ := surj z
  rw [antipode_bialgHom,comp,comp,inv]

end CatLib.QuantumGroup.Borel.Canonical
