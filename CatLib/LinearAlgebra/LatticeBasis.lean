/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:46:10 +08:00
-/
module

public import Mathlib.Algebra.Module.Lattice
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Simultaneous bases for lattices and their field models

A basis of a free lattice in a coordinate space extends first to the
fraction field and then to any field extension. The resulting basis
recovers the original integral and rational forms under restriction.
-/

public section
open Module Submodule

variable {ι J R K : Type*} [Fintype ι] [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {L : Submodule R (ι → K)} [IsLattice K L]

theorem Submodule.IsLattice.simultaneous_basis (F : Type*) [Field F] [Algebra K F]
    [Algebra R F] [IsScalarTower R K F] (b : Basis J R L) :
    let f := (Algebra.linearMap K F).compLeft ι
    ∃ e : Basis J F (ι → F),
      span R (Set.range e) = L.map (f.restrictScalars R) ∧
      span K (Set.range e) = LinearMap.range f := by
  classical
  let f := (Algebra.linearMap K F).compLeft ι
  let c := b.extendOfIsLattice K
  let e := (c.baseChange F).map (TensorProduct.piScalarRight K F F ι)
  have he : (e : J → ι → F) = f ∘ c := by
    funext j i
    simp [e,f,Algebra.algebraMap_eq_smul_one]
  refine ⟨e,?_,?_⟩
  · have hb : (e : J → ι → F) = (f.restrictScalars R ∘ₗ L.subtype) ∘ b := by
      rw [he]
      funext j
      simp [c]
    rw [hb, Set.range_comp, ← map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_comp, range_subtype]
  · rw [he, Set.range_comp, ← map_span, c.span_eq, Submodule.map_top]
