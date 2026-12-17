/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:24:05 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.HopfAlgebra.PrimeDimensionCharacters
public import CatLib.HopfAlgebra.FiniteModuleRep.PointedDimension
public import CatLib.HopfAlgebra.Descent.Commutativity

/-! # Prime-dimensional Hopf algebras over characteristic-zero fields

The complex representation category is pointed, so all the Wedderburn
blocks are one-dimensional. Descending commutativity through the field
of structure constants works over every characteristic-zero ground field.
Applying this also to the dual proves the cyclic group algebra
classification over an algebraically closed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDimension
open CategoryTheory MonoidalCategory Module HopfAlgebra FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- Over ℂ the simple representations of a prime-dimensional Hopf algebra
have dimension one, hence their matrix blocks commute. -/
theorem commute_complex (H : Type*) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    (hp : (finrank ℂ H).Prime) (a b : H) : Commute a b := by
  let := isSemisimpleRing ℂ H hp
  let C := FiniteModuleRep ℂ H
  let := rigidCategory (finite_antipode_bijective ℂ H)
  let := semisimpleFusion ℂ H
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  exact commute_of_pointed ℂ H (FusionGrading.pointed_of_prime_globalFPDim hp (fusionGlobalFPDim_eq_finrank ℂ H)) a b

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

/-- Kac–Zhu (EGNO 9.14.7) over the algebraically closed ground field.
This is a bialgebra isomorphism and hence also respects the antipode. -/
def kacZhu [IsAlgClosed k] (hp : (finrank k H).Prime) :
    MonoidAlgebra k (Multiplicative (ZMod (finrank k H))) ≃ₐc[k] H := by
  let := nontrivial_groupLike_of_dual_commute k H hp (dual_commute k H hp)
  exact cyclicGroupAlgebraEquiv k H hp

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

