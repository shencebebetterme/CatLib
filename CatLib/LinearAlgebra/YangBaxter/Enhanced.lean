/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, YangBaxter/Enhanced, YangBaxter/BraidRep, YangBaxter/Invariant.
-/
module

public import CatLib.BraidGroup.Markov
public import CatLib.LinearAlgebra.YangBaxter.PartialTrace
public import CatLib.LinearAlgebra.YangBaxter.SiteOperator
public import Mathlib.Analysis.Complex.Basic
public import CatLib.BraidGroup.Words
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

@[expose] public section

/-!
# Enhanced Yang–Baxter operators

An enhanced Yang–Baxter operator on a finite-dimensional complex vector space `V` is a
quadruple `(R, μ, a, b)`: a solution `R` of the Yang–Baxter equation on `V ⊗ V`, an automorphism
`μ` of `V` such that `μ ⊗ μ` commutes with `R`, and two non-zero scalars `a`, `b` that record the
partial traces of `R^{±1} ∘ (id ⊗ μ)`.

## Main definitions

* `CatLib.YangBaxter.EnhancedYangBaxterOperator`: the structure.
-/

open TensorProduct

namespace CatLib.YangBaxter

/-- An enhanced Yang–Baxter operator `(R, μ, a, b)` on a finite-dimensional complex vector
space `V`: linear automorphisms `R` of `V ⊗ V` and `μ` of `V` and invertible complex numbers
`a`, `b` such that

1. `(R ⊗ id) (id ⊗ R) (R ⊗ id) = (id ⊗ R) (R ⊗ id) (id ⊗ R)` on `V ⊗ V ⊗ V` (the Yang–Baxter
   equation; `id ⊗ R` is `lTensorAssoc ℂ V R`);
2. `R (μ ⊗ μ) = (μ ⊗ μ) R`;
3. `Tr₂ (R (id ⊗ μ)) = a b • id` and `Tr₂ (R⁻¹ (id ⊗ μ)) = a⁻¹ b • id`, where `Tr₂` is the
   partial trace over the second tensor factor.

See more: murakami-intro-volume-conjecture p.4
Convention: Id ⊗ R acts on (V ⊗ V) ⊗ V through the associativity isomorphism of the tensor product; the non-zero scalars a, b are units of ℂ; R and μ are linear equivalences. -/
structure EnhancedYangBaxterOperator (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] where
  /-- The `R`-matrix, a linear automorphism of `V ⊗ V`. -/
  R : (V ⊗[ℂ] V) ≃ₗ[ℂ] (V ⊗[ℂ] V)
  /-- The enhancement, a linear automorphism of `V`. -/
  μ : V ≃ₗ[ℂ] V
  /-- The first scalar, a non-zero complex number. -/
  a : ℂˣ
  /-- The second scalar, a non-zero complex number. -/
  b : ℂˣ
  yang_baxter : LinearMap.rTensor V R.toLinearMap ∘ₗ lTensorAssoc ℂ V R.toLinearMap ∘ₗ
      LinearMap.rTensor V R.toLinearMap =
    lTensorAssoc ℂ V R.toLinearMap ∘ₗ LinearMap.rTensor V R.toLinearMap ∘ₗ
      lTensorAssoc ℂ V R.toLinearMap
  comm : R.toLinearMap ∘ₗ TensorProduct.map μ.toLinearMap μ.toLinearMap =
    TensorProduct.map μ.toLinearMap μ.toLinearMap ∘ₗ R.toLinearMap
  trace_R : partialTraceRight ℂ V V (R.toLinearMap ∘ₗ LinearMap.lTensor V μ.toLinearMap) =
    ((a : ℂ) * (b : ℂ)) • LinearMap.id
  trace_R_symm : partialTraceRight ℂ V V
      (R.symm.toLinearMap ∘ₗ LinearMap.lTensor V μ.toLinearMap) =
    ((a : ℂ)⁻¹ * (b : ℂ)) • LinearMap.id

end CatLib.YangBaxter

/-!
# The braid group representation of an enhanced Yang–Baxter operator

An enhanced Yang–Baxter operator `(R, μ, a, b)` on `V` gives a representation of every braid
group `B_n` on the tensor power `V^{⊗ n}`: the Artin generator `σ i` acts by the `R`-matrix on
two adjacent tensor factors.

## Main definitions

* `CatLib.YangBaxter.EnhancedYangBaxterOperator.braidRep`: the homomorphism `Φ : B_n → GL (V^{⊗ n})`.
-/

open TensorProduct

namespace CatLib.YangBaxter

namespace EnhancedYangBaxterOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The representation `Φ` of the braid group `B_n` on the tensor power `V^{⊗ n}` given by an
enhanced Yang–Baxter operator: the homomorphism `B_n → GL (V^{⊗ n})` that sends the Artin
generator `σ i` to `Id^{⊗ i} ⊗ R ⊗ Id^{⊗ (n - i - 2)}`, the `R`-matrix acting on the tensor
factors `i` and `i + 1`. It only depends on `R`.

See more: murakami-intro-volume-conjecture p.4
Convention: tensor factors and generators are numbered from 0, so that the generator σ_i of the source, which is `σ (i - 1)` here, goes to Id^{⊗(i-1)} ⊗ R ⊗ Id^{⊗(n-i-1)}. -/
noncomputable def braidRep (E : EnhancedYangBaxterOperator V) (n : ℕ) :
    CatLib.ArtinBraid.GroupOn n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V) :=
  CatLib.ArtinBraid.GroupOn.lift
    (fun i => Units.map (adjacentSite ℂ V n i).toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv E.R))
    (fun _ _ h => Units.ext (adjacentSite_commute h _ _).eq)
    (fun _ _ h => Units.ext (adjacentSite_braid h.symm _ E.yang_baxter))

end EnhancedYangBaxterOperator

end CatLib.YangBaxter

/-!
# The braid invariant of an enhanced Yang–Baxter operator

An enhanced Yang–Baxter operator `(R, μ, a, b)` on `V` attaches to every braid `β` on `n` strands
the complex number `T (β) = a^{-w(β)} b^{-n} Tr (Φ (β) ∘ μ^{⊗ n})`, where `w` is the exponent sum
and `Φ` the braid group representation on `V^{⊗ n}`.

## Main definitions

* `CatLib.YangBaxter.EnhancedYangBaxterOperator.invariant`: the number `T (β)`.
-/

open TensorProduct

namespace CatLib.YangBaxter

namespace EnhancedYangBaxterOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The number `T_{(R, μ, a, b)} (β) = a^{-w(β)} b^{-n} Tr (Φ (β) ∘ μ^{⊗ n})` attached by an
enhanced Yang–Baxter operator to a braid `β` on `n` strands: `w(β)` is the exponent sum of `β`,
`Φ` is the representation `braidRep` of `B_n` on `V^{⊗ n}`, `μ^{⊗ n}` is the `n`-th tensor power
of `μ`, and `Tr` is the trace of endomorphisms of `V^{⊗ n}`.

See more: murakami-intro-volume-conjecture p.5
Convention: the trace is the ordinary trace on End(V^{⊗n}); it equals the iterated partial trace Tr_1(Tr_2(⋯Tr_n(·)⋯)) of the source. -/
noncomputable def invariant (E : EnhancedYangBaxterOperator V) {n : ℕ} (β : CatLib.ArtinBraid.GroupOn n) :
    ℂ :=
  (E.a : ℂ) ^ (-Multiplicative.toAdd (CatLib.ArtinBraid.writhe n β)) * (E.b : ℂ) ^ (-(n : ℤ)) *
    LinearMap.trace ℂ (⨂[ℂ]^n V)
      ((E.braidRep n β : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
        PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap)

end EnhancedYangBaxterOperator

end CatLib.YangBaxter
