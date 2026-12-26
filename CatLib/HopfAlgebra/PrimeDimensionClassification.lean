/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:24:05 +08:00
-/
module

public import CatLib.HopfAlgebra.PrimeDimensionCharacters
public import CatLib.HopfAlgebra.Descent.Commutativity
import Canon.RingTheory.HopfAlgebra.PrimeDimension.Proofs

/-! # Prime-dimensional Hopf algebras over characteristic-zero fields

The Radford and character argument of R798–800 gives a cyclic group
algebra over an algebraically closed field. Commutativity and
cocommutativity descend to arbitrary ground fields of characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDimension
open Module HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- The group-like elements themselves form a cyclic group of full order. -/
theorem cyclic_groupLike (k H : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [Ring H] [HopfAlgebra k H] (hp : (finrank k H).Prime) :
    IsCyclic (GroupLike k H) ∧ Nat.card (GroupLike k H) = finrank k H :=
  (isCommutative_isCocomm_isCyclic_groupLike_of_prime_finrank_proved k hp H rfl).2.2.2

/-- Any two such Hopf algebras of the same prime dimension are isomorphic,
even when their carriers are in different universes. -/
theorem unique_of_prime (k H H' : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [Ring H] [HopfAlgebra k H] [Ring H'] [HopfAlgebra k H']
    (hp : (finrank k H).Prime) (same : finrank k H' = finrank k H) :
    ∃ e : H ≃ₐc[k] H', ∀ x, e (antipode k x) = antipode k (e x) :=
  (finrank_monoidAlgebra_and_exists_bialgEquiv_of_prime_finrank_proved k hp).2.2 H H' rfl same

/-- The group-like generator from R800 implies commutativity over ℂ. -/
theorem commute_complex (H : Type*) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    (hp : (finrank ℂ H).Prime) (a b : H) : Commute a b :=
  (isCommutative_isCocomm_isCyclic_groupLike_of_prime_finrank_proved ℂ hp H rfl).1 a b

variable (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Commutativity already descends to every characteristic-zero ground
field, including fields of arbitrarily large transcendence degree. -/
theorem commute (hp : (finrank k H).Prime) (x y : H) : Commute x y := by
  let := isSemisimpleRing k H hp
  exact ScalarDescent.commute_of_complex k H (fun A _ _ _ _ dim => commute_complex A (dim.symm ▸ hp)) x y

/-- The dual convolution algebra is commutative over the original field. -/
theorem dual_commute (hp : (finrank k H).Prime) (a b : WithConv (Module.Dual k H)) : Commute a b := by
  let D := WithConv (Module.Dual k H)
  let := QuantumDouble.dualHopfAlgebra k H
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
  have dim := (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq.trans (Subspace.dual_finrank_eq ..)
  exact commute k D (dim.symm ▸ hp) a b

/-- Every characteristic-zero Hopf algebra of prime dimension is cocommutative. -/
theorem isCocomm (hp : (finrank k H).Prime) : Coalgebra.IsCocomm k H := by
  constructor
  refine LinearMap.ext fun x => ?_
  have sep (s t : H) (e : ∀ f : Module.Dual k H, f s = f t) : s = t :=
    (Module.evalEquiv k H).injective (LinearMap.ext e)
  apply FiniteDual.tensor_ext id id sep sep
  intro a b
  have swap (t : H ⊗[k] H) :
      FiniteDual.pair a b (TensorProduct.comm k H H t) = FiniteDual.pair b a t := by
    induction t with
    | tmul v w => simp [FiniteDual.pair_tmul,mul_comm]
    | add v w hv hw => simp [hv,hw]
  change FiniteDual.pair a b (TensorProduct.comm k H H (Coalgebra.comul x)) = _
  rw [swap]
  have eq := congrArg (fun f : WithConv (Module.Dual k H) => f.ofConv x)
    (dual_commute k H hp (WithConv.toConv b) (WithConv.toConv a)).eq
  simp only [Tannaka.pair_mul] at eq
  change FiniteDual.pair b a (Coalgebra.comul x) = FiniteDual.pair a b (Coalgebra.comul x)
  exact eq

omit [FiniteDimensional k H] in
theorem exists_cyclic_equiv [IsAlgClosed k] (hp : (finrank k H).Prime) :
    Nonempty (H ≃ₐc[k] MonoidAlgebra k (Multiplicative (ZMod (finrank k H)))) :=
  nonempty_bialgEquiv_monoidAlgebra_of_prime_finrank_proved k hp H rfl

/-- Kac–Zhu (EGNO 9.14.7) over the algebraically closed ground field.
This is a bialgebra isomorphism and hence also respects the antipode. -/
def kacZhu [IsAlgClosed k] (hp : (finrank k H).Prime) :
    MonoidAlgebra k (Multiplicative (ZMod (finrank k H))) ≃ₐc[k] H :=
  (exists_cyclic_equiv k H hp).some.symm

/-- Over a general ground field the classification holds after extension to
an algebraic closure. The original algebra need not be a split group algebra. -/
def kacZhu_baseChange (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    (hp : (finrank k H).Prime) :
    MonoidAlgebra K (Multiplicative (ZMod (finrank k H))) ≃ₐc[K] (K ⊗[k] H) := by
  let := Algebra.charZero_of_charZero k K
  have rank : finrank K (K ⊗[k] H) = finrank k H := Module.finrank_baseChange ..
  rw [← rank]
  exact kacZhu K (K ⊗[k] H) (rank.symm ▸ hp)

end CatLib.PrimeDimension

