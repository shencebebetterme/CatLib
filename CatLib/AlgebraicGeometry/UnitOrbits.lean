/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:02:48 +08:00
-/
module

public import CatLib.AlgebraicGeometry.QuadraticOrbits
public import CatLib.AlgebraicGeometry.UnitsTangent

/-!
# Polynomial gauge orbits under the units of a finite-dimensional algebra

Both `g` and `g⁻¹` are regular parameters, with derivatives `a` and `-a` at
the identity. We specialize the quadratic finiteness criterion to such gauges.
-/

@[expose] public section
noncomputable section

namespace CatLib.Affine

variable (k E : Type*) [Field k] [IsAlgClosed k] [Ring E] [Algebra k E] [Module.Finite k E]

/-- The affine parametrization of `Eˣ` with tangent vectors `1 + εa`. -/
def unitParameters : Parameters k (UnitsAlgebra k E) Eˣ E where
  eval := (UnitsAlgebra.equiv k E).symm
  separates := by
    have := UnitsAlgebra.isDomain k E
    have := UnitsAlgebra.finiteType k E
    intro b c h
    apply points_separate (k := k)
    intro p
    obtain ⟨g, rfl⟩ := (UnitsAlgebra.equiv k E).symm.surjective p
    exact h g
  base := 1
  tangent := UnitsAlgebra.tangent k
  residue := UnitsAlgebra.fst_tangent k

theorem regular_unit : (unitParameters k E).Regular (fun g => g.val) (fun a => a) := by
  intro l
  obtain ⟨b, c, h, d⟩ := UnitsAlgebra.exists_functions k l
  refine ⟨b, fun g => ?_, fun a => (d a).1⟩
  simpa only [Equiv.apply_symm_apply] using! (h ((UnitsAlgebra.equiv k E).symm g)).1

theorem regular_inv : (unitParameters k E).Regular (fun g => g.inv) (fun a => -a) := by
  intro l
  obtain ⟨b, c, h, d⟩ := UnitsAlgebra.exists_functions k l
  refine ⟨c, fun g => ?_, fun a => (d a).2⟩
  simpa only [Equiv.apply_symm_apply] using! (h ((UnitsAlgebra.equiv k E).symm g)).2

variable {k E} {X V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] {v : X → V}

/-- A quadratic structure is rigid up to finitely many choices if its infinitesimal
deformations are all produced by the given changes of bases. -/
theorem finite_unit_orbits (r : Setoid X) (hv : Function.Injective v)
    (L : V →ₗ[k] V →ₗ[k] W) (hL : ∀ x, L (v x) (v x) = 0)
    (act : X → Eˣ → X) (base : ∀ x, act x 1 = x)
    (orbit : ∀ x z, r z x ↔ ∃ y, act x y = z) (der : X → E → V)
    (reg : ∀ x, (unitParameters k E).Regular (fun y => v (act x y)) (der x))
    (exactness : ∀ x z, L z (v x) + L (v x) z = 0 → ∃ t, der x t = z) :
    Finite (Quotient r) := by
  have := UnitsAlgebra.isDomain k E
  have := UnitsAlgebra.finiteType k E
  have := UnitsAlgebra.formallySmooth k E
  exact finite_quadratic_quotient r hv L hL (unitParameters k E)
    (UnitsAlgebra.equiv k E).symm.surjective act base orbit der reg exactness

end CatLib.Affine
