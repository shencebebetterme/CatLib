/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:25:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculeBounds
public import CatLib.HopfAlgebra.Quantum.SignedLetters

/-! # Ranks of twisted grouplikes for the defining minuscule representations -/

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

open MinusculeOrbit
include hJ pair hq hd det odd surj fin conn powK large


/-- The defining orbit of sl(n+1) gives the Lie rank bound. -/
theorem typeA_bounds (hl : l.Prime) (hn : 1 ≤ n) (hA : D.A = CartanMatrix.A n)
    (small : n+1 < l) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧
    (∀ g : GroupLike k (TwistedBy J), g ^ l = 1) ∧
    Group.rank (GroupLike k (TwistedBy J)) ≤ n := by
  have ex : ∃ o : MinusculeOrbit D.A (Fin (n+1)),
      (∀ i, o.label (Fin.last n) i ≤ 0) ∧ (∃ i, o.label (Fin.last n) i = -1) ∧
      ∀ p : Fin (n+1) → Prop, p (Fin.last n) →
        (∀ i b, p b → p (o.reflect i b)) → ∀ b, p b := by
    rw [hA]
    exact ⟨vectorA n,vectorA_low,vectorA_edge hn,vectorA_connected⟩
  obtain ⟨o,low,edge,reach⟩ := ex
  obtain ⟨comm,pow,rank,_⟩ := minuscule_bounds π pair hq hd det odd surj fin conn powK large
    hJ hl o _ low edge reach (by simpa using small)
  exact ⟨comm,pow,by simpa using rank⟩

/-- The signed letters of sp(2n) and so(2n) pair with their negatives. -/
theorem typeCD_bounds (hl : l.Prime)
    (family : (2 ≤ n ∧ D.A = (CartanMatrix.C n).transpose) ∨
      (4 ≤ n ∧ D.A = (CartanMatrix.D n).transpose)) (small : 2*n < l) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧
    (∀ g : GroupLike k (TwistedBy J), g ^ l = 1) ∧
    Group.rank (GroupLike k (TwistedBy J)) ≤ n := by
  have pos : 0 < n := by rcases family with h|h <;> omega
  obtain ⟨fork,hn,hA⟩ : ∃ fork : Bool, (4 ≤ n ∨ fork = false) ∧
      D.A = (Signed.matrix fork n).transpose := by
    rcases family with h|h
    · exact ⟨false,Or.inr rfl,h.2⟩
    exact ⟨true,Or.inl h.1,h.2⟩
  have ex : ∃ o : MinusculeOrbit D.A (Bool × Fin n),
      (∀ i, o.label (Signed.lowest pos) i ≤ 0) ∧ (∃ i, o.label (Signed.lowest pos) i = -1) ∧
      (∀ p : Bool × Fin n → Prop, p (Signed.lowest pos) →
        (∀ i b, p b → p (o.reflect i b)) → ∀ b, p b) ∧
      ∀ b, o.label (!b.1,b.2) = -o.label b := by
    rw [hA]
    exact ⟨Signed.vector fork hn,Signed.low fork hn pos,Signed.edge fork hn pos,
      Signed.connected fork hn pos,Signed.opposite fork hn⟩
  obtain ⟨o,low,edge,reach,opp⟩ := ex
  obtain ⟨comm,pow,_,rank⟩ := minuscule_bounds π pair hq hd det odd surj fin conn powK large
    hJ hl o _ low edge reach (by simpa using small)
  exact ⟨comm,pow,by simpa using rank (fun b => (!b.1,b.2)) opp⟩

end CatLib.QuantumGroup.Borel.Canonical
