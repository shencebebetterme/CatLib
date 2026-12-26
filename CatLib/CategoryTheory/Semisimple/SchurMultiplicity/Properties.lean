/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Semisimple.SchurMultiplicity.
-/
module
public import CatLib.CategoryTheory.Semisimple.SchurMultiplicity

@[expose] public section
/-! # Multiplicities in finite direct sums of objects with scalar endomorphisms -/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C}

/-- The scalar by which an endomorphism of a member of a family with scalar endomorphisms
acts. -/
noncomputable def scalar (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (i : I)
    (f : X i ⟶ X i) : k :=
  Classical.choose (hs i f)

/-- An endomorphism of `X i` is its scalar times the identity. -/
theorem scalar_smul_id (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (i : I)
    (f : X i ⟶ X i) : scalar hs i f • 𝟙 (X i) = f :=
  (Classical.choose_spec (hs i f)).symm

/-- The scalar of `c • 𝟙` is `c`, when the identity of `X i` is not zero. -/
theorem scalar_eq (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) {f : X i ⟶ X i} {c : k} (h : f = c • 𝟙 (X i)) : scalar hs i f = c := by
  have h1 : (scalar hs i f - c) • 𝟙 (X i) = 0 := by
    rw [sub_smul, scalar_smul_id, ← h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hX)

namespace Decomposition

variable {Z : C}

end Decomposition

namespace Decomposition

variable {Z : C}

end Decomposition

end CategoryTheory.Semisimple
