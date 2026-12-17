/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:40:21 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
public import CatLib.TensorCategory.Basic
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.RingTheory.Finiteness.Small

/-! # Tensor categories of representations (EGNO 5.3.7(ii)) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory
universe u v
variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (h : HasBijectiveAntipode k A)

/-- Finite-dimensional representations of a Hopf algebra in EGNO's sense
form a tensor category. Only the representation spaces must be finite dimensional. -/
theorem isTensorCategory :
    letI := rigidCategory h
    IsTensorCategory k (FiniteModuleRep k A) := by
  let := rigidCategory h
  exact { unit_scalars := (ringCategory k A).unit_scalars }

/-- Package the given structures, using the two antipode actions for duals. -/
abbrev tensorCategory : TensorCategory k (FiniteModuleRep k A) := by
  letI := rigidCategory h
  letI := isTensorCategory h
  exact TensorCategory.ofExisting k _

/-- Pass to a small algebra representative to apply the equivalence with
finitely generated modules, even when the given algebra lives in a larger universe. -/
theorem finiteAbelianOfLarge (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B]
    [FiniteDimensional k B] : FiniteAbelianCategory k (FiniteModuleRep k B) := by
  let := Module.Finite.small.{u} k B
  let e : Shrink.{u} B ≃ₐ[k] B := Shrink.algEquiv k B
  let : (restrictEquivalence k e).functor.Linear k :=
    inferInstanceAs ((restrict k e.toAlgHom).Linear k)
  exact FiniteAbelianCategory.ofLinearEquivalence k (restrictEquivalence k e)

/-- When the Hopf algebra is finite dimensional, the abelian category is
finite as well, as required for the finite reconstruction theorem. -/
abbrev finiteTensorCategory [FiniteDimensional k A] :
    FiniteTensorCategory k (FiniteModuleRep k A) := by
  letI := rigidCategory h
  letI := isTensorCategory h
  letI := finiteAbelianOfLarge k A
  exact FiniteTensorCategory.ofExisting k _

end CatLib.FiniteModuleRep
