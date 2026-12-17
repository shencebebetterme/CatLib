/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:28:48 +08:00
-/
module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Small representatives for finite-dimensional bialgebras

A natural endomorphism of a fiber functor can live in a larger universe
than the field. To pass to isomorphism classes in EGNO 5.2.3, shrink the
underlying algebra and transport its coalgebra along the algebra isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped TensorProduct
universe w

section Transport
variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Bialgebra k B]

/-- Pull back the coalgebra of a bialgebra, keeping the given algebra on the source. -/
@[instance_reducible] def transportBialgebra (e : A ≃ₐ[k] B) : Bialgebra k A := by
  letI := e.toLinearEquiv.coalgebra k
  let c := (Bialgebra.counitAlgHom k B).comp e.toAlgHom
  let d := (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).comp
    ((Bialgebra.comulAlgHom k B).comp e.toAlgHom)
  exact Bialgebra.mk' k A (map_one c) (map_mul c _ _) (map_one d) (map_mul d _ _)

/-- The transporting isomorphism preserves both comultiplication and counit. -/
def transportBialgEquiv (e : A ≃ₐ[k] B) :
    letI := transportBialgebra e
    A ≃ₐc[k] B := by
  letI := transportBialgebra e
  refine BialgEquiv.ofAlgEquiv e rfl (AlgHom.ext fun a => ?_)
  change TensorProduct.map e.toLinearMap e.toLinearMap
    (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
      (Coalgebra.comul (R := k) (e a))) = Coalgebra.comul (R := k) (e a)
  generalize Coalgebra.comul (R := k) (e a) = t
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

end Transport

/-- A finite-dimensional bialgebra over the given field, in its universe. -/
structure FiniteBialgebra (k : Type w) [Field k] where
  A : Type w
  [ring : Ring A]
  [bialgebra : Bialgebra k A]
  [finite : FiniteDimensional k A]

namespace FiniteBialgebra
attribute [instance] ring bialgebra finite
variable (k : Type w) [Field k]

/-- Use finite dimensionality to choose a representative in the field's universe. -/
def ofLarge (B : Type*) [Ring B] [Bialgebra k B] [FiniteDimensional k B] :
    FiniteBialgebra k := by
  letI := Module.Finite.small.{w} k B
  let e : Shrink.{w} B ≃ₐ[k] B := Shrink.algEquiv k B
  letI := transportBialgebra e
  exact { A := Shrink.{w} B, finite := FiniteDimensional.of_injective e.toLinearMap e.injective }

/-- The choice of small representative does not change the bialgebra up to isomorphism. -/
def shrinkEquiv (B : Type*) [Ring B] [Bialgebra k B] [FiniteDimensional k B] :
    (ofLarge k B).A ≃ₐc[k] B := by
  letI := Module.Finite.small.{w} k B
  exact transportBialgEquiv (Shrink.algEquiv k B : Shrink.{w} B ≃ₐ[k] B)

instance : Setoid (FiniteBialgebra k) where
  r A B := Nonempty (A.A ≃ₐc[k] B.A)
  iseqv := {
    refl := fun A => ⟨BialgEquiv.refl k A.A⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- Isomorphism classes on the algebra side of EGNO 5.2.3. -/
abbrev Classes := Quotient (inferInstance : Setoid (FiniteBialgebra k))

end FiniteBialgebra
end CatLib
