/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:33:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LowestBounds
public import CatLib.HopfAlgebra.Quantum.OddVectorExtremal

/-! # Ranks of twisted grouplikes for the odd orthogonal representation -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel.Canonical
open Module HopfAlgebra Coalgebra WithConv SkewGeneration TriangularDecomposition CoradicalGenerators
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} {H : Type} [Field k] [Ring H] [HopfAlgebra k H] {n : ℕ}
    {D : Datum k (Fin n)} (π : U D →ₐc[k] H)
variable [IsAlgClosed k] [FiniteDimensional k H]
    (pair : Paired π) {l : ℕ} (hq : IsPrimitiveRoot D.q l)
    (hd : ∀ i, (D.d i).Coprime l) (det : l.Coprime D.A.det.natAbs) (odd : Odd l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    (large : (BialgHom.id k H).toAlgHom ≠ (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))

variable [CharZero k] {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

open OddVector
include hJ pair hq hd det odd surj fin conn powK large


/-- The 2n+1 weights, including the zero weight, give the Lie rank bound. -/
theorem typeB_bounds (hl : l.Prime) (hn : 2 ≤ n) (hA : D.A = (CartanMatrix.B n).transpose)
    (small : 2*n+1 < l) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧
    (∀ g : GroupLike k (TwistedBy J), g ^ l = 1) ∧
    Group.rank (GroupLike k (TwistedBy J)) ≤ n := by
  have h : (graph hn).Valid D.d D.A := hA.symm ▸ valid hn D.d
  have nz := two_ne hn D (l := l) (by omega) (hq.pow_of_coprime _ (hd (short hn)))
  have period (i : Fin n) : character D i ^ l = 1 := by
    have t : IsPrimitiveRoot (D.param i) l := hq.pow_of_coprime _ (hd i)
    unfold character
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,t.pow_eq_one,one_zpow]
  obtain ⟨comm,pow,_,rank⟩ := lowest_bounds π pair hq hd det odd surj fin conn powK large
    ((graph hn).action D h) hJ hl (Pi.basisFun k _ (Fin.last (2*n)))
    (LinearMap.proj (Fin.last (2*n))) (character D) period (raise hn D h) (lower hn D h)
    (wt hn D h) (extremal hn D h nz _ (Or.inr rfl)) (separates hn D h nz) (moves hn D h nz)
    (by simpa using small)
  obtain ⟨b,nd,inv⟩ := form hn D h nz
  have t := rank b nd inv
  rw [finrank_pi,Fintype.card_fin] at t
  exact ⟨comm,pow,by omega⟩

end CatLib.QuantumGroup.Borel.Canonical
