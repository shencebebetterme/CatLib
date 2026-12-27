/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionRing.Table.Laws
public import Mathlib.Algebra.Group.TypeTags.Basic

@[expose] public section

/-! # Fusion multiplicities on arbitrary label sets -/

namespace CatLib.FusionTable

/-- Two fusion rules are equivalent when a bijection of the labels carries one to the other. -/
def Relabels {I J : Type*} (N : I → I → I → ℕ) (M : J → J → J → ℕ) : Prop :=
  ∃ e : I ≃ J, ∀ x y z, N x y z = M (e x) (e y) (e z)

/-- Equivalence of fusion rules is symmetric. -/
theorem Relabels.symm {I J : Type*} {N : I → I → I → ℕ} {M : J → J → J → ℕ}
    (h : Relabels N M) : Relabels M N := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x y z => by rw [he, e.apply_symm_apply, e.apply_symm_apply,
    e.apply_symm_apply]⟩

/-- Equivalence of fusion rules is transitive. -/
theorem Relabels.trans {I J K : Type*} {N : I → I → I → ℕ} {M : J → J → J → ℕ}
    {L : K → K → K → ℕ} (h : Relabels N M) (h' : Relabels M L) :
    Relabels N L := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun x y z => by rw [he, he']; rfl⟩

@[refl] theorem Relabels.refl {I : Type*} (N : I → I → I → ℕ) : Relabels N N :=
  ⟨Equiv.refl _, fun _ _ _ => rfl⟩

/-- Express fusion coefficients using a different set of labels. -/
def reindex {I J : Type*} (N : I → I → I → ℕ) (e : J ≃ I) (x y z : J) : ℕ :=
  N (e x) (e y) (e z)

theorem relabels_reindex {I J : Type*} (N : I → I → I → ℕ) (e : J ≃ I) :
    Relabels (reindex N e) N :=
  ⟨e, fun _ _ _ => rfl⟩

/-- The structure constants of the multiplicative basis of a group ring. -/
@[to_additive /-- Structure constants in additive notation. -/]
def ofMul (G : Type*) [Mul G] [DecidableEq G] (a b c : G) : ℕ :=
  if a * b = c then 1 else 0

end CatLib.FusionTable
