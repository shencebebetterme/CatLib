/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, GroupAlgebra/FreeGroupMagnus, GroupAlgebra/BaseChange.
-/
module

public import CatLib.GroupTheory.GroupAlgebra.Augmentation

@[expose] public section

open MonoidAlgebra

namespace CatLib.GroupAlgebra

section Lin

variable (R : Type*) [CommRing R] {G M : Type*} [AddCommGroup M] [Module R M]

/-- The `R`-linear extension to `R[G]` of a function on `G` with values in an `R`-module. -/
noncomputable def lin (f : G → M) : MonoidAlgebra R G →ₗ[R] M :=
  Finsupp.linearCombination R f ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The linear extension in terms of the coefficients. -/
lemma lin_apply (f : G → M) (x : MonoidAlgebra R G) :
    lin R f x = Finsupp.linearCombination R f x.coeff :=
  rfl

/-- The linear extension on a basis element. -/
@[simp]
lemma lin_single (f : G → M) (g : G) (a : R) : lin R f (single g a) = a • f g := by
  simp [lin]

end Lin

/-- A group is *dimension separated* when every element other than `1` is told apart from `1`
by an integer-valued function whose linear extension kills a power of the augmentation ideal
of the integral group ring. -/
def DimSeparated (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (m : ℕ) (v : G → ℤ), (∀ x ∈ augPow ℤ G m, lin ℤ v x = 0) ∧ v g ≠ v 1

end CatLib.GroupAlgebra
