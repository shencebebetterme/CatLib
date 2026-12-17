/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:58:58 +08:00
-/
module

public import CatLib.RepresentationTheory.ProjectiveRightAction
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-! # Isomorphism classes of projective irreducibles with fixed factor set -/

@[expose] public section
namespace CatLib
universe u v
variable {k : Type u} {H : Type v} [Field k] [Monoid H]

/-- A finite-dimensional irreducible projective representation with lifts
r_y r_x = α(x,y) r_{xy}. -/
structure ProjectiveIrrep (α : H → H → kˣ) where
  /-- The finite-dimensional representation space V. -/
  space : FGModuleCat.{u} k
  /-- The chosen projective operators r_x : V ≃ V. -/
  action : ProjectiveRightAction α space
  /-- No invariant subspace lies strictly between 0 and V, and V ≠ 0. -/
  irreducible : action.Irreducible

/-- Identify two lifts exactly when there is an invertible intertwiner
f r_x = s_x f for every x ∈ H. -/
def ProjectiveIrrep.isoSetoid (α : H → H → kˣ) : Setoid (ProjectiveIrrep α) where
  r p q := Nonempty (p.action.IntertwiningEquiv q.action)
  iseqv := {
    refl := fun _ => ⟨⟨LinearEquiv.refl k _, fun _ _ => rfl⟩⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- Irr_α(H) is the quotient of irreducible α-projective actions by linear isomorphism. -/
abbrev ProjectiveIrrepClass (α : H → H → kˣ) := Quotient (ProjectiveIrrep.isoSetoid α)

end CatLib
