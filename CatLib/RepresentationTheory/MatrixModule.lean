/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace CatLib.MatrixRep

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The space of column vectors `ι → k`, regarded as a module over `R` through the matrix
representation `ρ`: an element `a` acts by the matrix `ρ a`. -/
def asModule (_ρ : R →ₐ[k] Matrix ι ι k) : Type _ := ι → k

/-- The addition of column vectors. -/
instance (ρ : R →ₐ[k] Matrix ι ι k) : AddCommGroup (asModule ρ) :=
  inferInstanceAs (AddCommGroup (ι → k))

/-- The scalar multiplication of column vectors. -/
instance (ρ : R →ₐ[k] Matrix ι ι k) : Module k (asModule ρ) :=
  inferInstanceAs (Module k (ι → k))

/-- The action of `R` on column vectors through the matrices `ρ a`. -/
instance (ρ : R →ₐ[k] Matrix ι ι k) : Module R (asModule ρ) :=
  Module.compHom (ι → k) (ρ : R →+* Matrix ι ι k)

/-- An element `a` of `R` acts on a column vector by the matrix `ρ a`. -/
theorem asModule.smul_def (ρ : R →ₐ[k] Matrix ι ι k) (a : R) (v : asModule ρ) :
    a • v = (ρ a).mulVec v := rfl

/-- The action of `R` on column vectors is compatible with the scalar multiplication. -/
instance (ρ : R →ₐ[k] Matrix ι ι k) : IsScalarTower k R (asModule ρ) where
  smul_assoc c a v := by
    rw [asModule.smul_def, asModule.smul_def, map_smul]
    exact Matrix.smul_mulVec c (ρ a) v

/-- The space of column vectors is finite-dimensional. -/
instance (ρ : R →ₐ[k] Matrix ι ι k) : FiniteDimensional k (asModule ρ) :=
  inferInstanceAs (FiniteDimensional k (ι → k))

end CatLib.MatrixRep
