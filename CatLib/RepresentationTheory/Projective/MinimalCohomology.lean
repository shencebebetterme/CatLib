/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:08:11 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.AffineRestriction
public import CatLib.RepresentationTheory.Projective.MinimalRadical

/-! # Cohomological obstruction to a minimal counterexample

The inertia calculation supplies the transitivity and solvable
stabilizer needed in Liebler–Yellen, Lemma 2.4. One cocycle works on
all nonsolvable subgroups at once. The last theorem gives the result
in the small universe of Mathlib's bundled group cohomology.
-/

public section
namespace CatLib.IsCentralType.MinimalCounterexample

open Subgroup ProjectiveRep groupCohomology
attribute [local instance] characterAction

section
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]

/-- There is a single cocycle on the centralizer quotient that remains
nonprincipal after restriction to every nonsolvable subgroup. -/
theorem exists_nonprincipal_character (m : MinimalCounterexample k G)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (ne : A ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K) :
    ∃ f : (G ⧸ centralizer (A : Set G)) → (A →* kˣ), IsMulCocycle₁ f ∧
      ∀ T : Subgroup (G ⧸ centralizer (A : Set G)), ¬ Group.IsSolvable T →
        ¬ IsMulCoboundary₁ (fun t : T => f t.val) := by
  obtain ⟨ψ, X, _, χ, mul, J, solv, size, _, cent, stab⟩ := m.scalar_inertia A ne minimal
  have trans := X.affineAction_transitive mul cent J size stab
  exact ⟨_, X.affineTranslation_cocycle mul cent,
    X.affineTranslation_nonprincipal_subgroup mul cent J stab solv trans⟩

end

/-- First cohomology of the dual of a minimal abelian normal subgroup
does not vanish on any nonsolvable subgroup of the faithful quotient. -/
theorem nontrivial_character_H1 {k G : Type} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (m : MinimalCounterexample k G)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (ne : A ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    (T : Subgroup (G ⧸ centralizer (A : Set G))) (ns : ¬ Group.IsSolvable T) :
    Nontrivial (H1 (subgroupCharacterRepresentation A k T)) := by
  obtain ⟨ψ, X, _, χ, mul, J, solv, size, _, cent, stab⟩ := m.scalar_inertia A ne minimal
  exact X.nontrivial_character_H1_subgroup mul cent J stab solv
    (X.affineAction_transitive mul cent J size stab) T ns

end CatLib.IsCentralType.MinimalCounterexample
