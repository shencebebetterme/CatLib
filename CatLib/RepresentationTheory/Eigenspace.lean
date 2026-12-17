/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Eigenspaces of intertwining endomorphisms -/

@[expose] public section

namespace CatLib.RepresentationTheory

/-- For an intertwining endomorphism `A` of `ρ`, its `μ`-eigenspace is a
subrepresentation. This construction also works when `A` is not diagonalizable. -/
def eigenspaceSubrepresentation {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (A : ρ.IntertwiningMap ρ) (μ : k) : Subrepresentation ρ where
  toSubmodule := Module.End.eigenspace A.toLinearMap μ
  apply_mem_toSubmodule g v hv := by
    have h : A v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    exact Module.End.mem_eigenspace_iff.mpr (by
      change A (ρ g v) = μ • ρ g v
      rw [A.isIntertwining, h, map_smul])

end CatLib.RepresentationTheory
