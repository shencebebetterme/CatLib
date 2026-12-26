/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.BraidGroup.Basic

@[expose] public section
/-! # First lemmas on Artin's braid groups -/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- The universal property of Artin's presentation: elements of a group that satisfy far
commutation and the braid relation define a homomorphism from the braid group. -/
def lift {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (rels := artinRelators n) (f := f) (by
    rintro r (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · simp [hcomm i j h]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact hbraid i j h)

@[simp]
theorem lift_σ {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (i : Fin (n - 1)) : lift f hcomm hbraid (σ i) = f i :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms from a braid group that agree on the Artin generators are equal. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {φ ψ : BraidGroup n →* G}
    (h : ∀ i : Fin (n - 1), φ (σ i) = ψ (σ i)) : φ = ψ :=
  PresentedGroup.ext h

/-- The Artin generators generate the braid group. -/
theorem closure_range_σ (n : ℕ) :
    Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) = ⊤ :=
  PresentedGroup.closure_range_of _

end BraidGroup

end Braid
