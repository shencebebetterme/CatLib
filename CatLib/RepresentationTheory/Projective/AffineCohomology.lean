/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:01:46 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.AffineCocycle

/-! # Nonvanishing of the first cohomology of the character group

Mathlib's multiplicative cocycle API works in arbitrary universes.
For small groups the cocycle gives a nonzero element of the actual
first cohomology group, as in Liebler and Yellen, Lemma 2.4.
-/

@[expose] public section
namespace CatLib

open groupCohomology

/-- The cohomology class of a nonprincipal multiplicative cocycle
is nonzero. -/
theorem H1_ne_zero_of_nonprincipal {G M : Type} [Group G] [CommGroup M]
    [MulDistribMulAction G M] {f : G → M} (c : IsMulCocycle₁ f) (np : ¬ IsMulCoboundary₁ f) :
    H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ c) ≠ 0 := by
  intro eq
  have b := (H1π_eq_zero_iff (cocyclesOfIsMulCocycle₁ c)).mp eq
  exact np (isMulCoboundary₁_of_mem_coboundaries₁ f b)

namespace ProjectiveRep

open Subgroup

variable {k G : Type} [Field k] [Group G] {A : Subgroup G} [A.Normal]
  {ψ : G → G → kˣ} (X : ProjectiveRep ψ) [Nontrivial X.V]

attribute [local instance] characterAction

/-- The integral representation on the additive group underlying the
ordinary linear characters, with contragredient action. -/
noncomputable abbrev characterRepresentation (A : Subgroup G) [A.Normal] (k : Type) [Field k] :=
  Rep.ofMulDistribMulAction (G ⧸ centralizer (A : Set G)) (A →* kˣ)

/-- A projective character for the restricted multiplier yields a
nonzero cohomology class of the quotient by the centralizer. -/
theorem nontrivial_character_H1 [Finite G] {χ : A → kˣ}
    (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
    (cent : ∀ z ∈ centralizer (A : Set G), ∀ a : A, ψ z a = ψ a z)
    (b : Module.Basis G k (Module.End k X.V)) (hb : ∀ g, b g = X.ρ g)
    (hcard : (Nat.card G : k) ≠ 0) (ne : A ≠ ⊥) :
    Nontrivial (H1 (characterRepresentation A k)) := by
  have h := H1_ne_zero_of_nonprincipal (X.affineTranslation_cocycle mul cent)
    (X.affineTranslation_nonprincipal mul cent b hb hcard ne)
  exact ⟨_, 0, h⟩

end ProjectiveRep
end CatLib
