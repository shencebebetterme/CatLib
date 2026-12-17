/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:23:33 +08:00
-/
import CatLib.RepresentationTheory.Projective.RelativeLift

open CatLib CatLib.ProjectiveRep

variable {k G : Type*} [Field k] [Group G] [Finite G] {ψ : G → G → kˣ}

example (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))
    (hcard : (Nat.card G : k) ≠ 0)
    (h : ∀ g : G, g ≠ 1 → ∃ t : G, Commute t g ∧ ψ t g ≠ ψ g t) :
    IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc) :=
  isSimpleRing_of_no_regular hc hcard h

example [IsAlgClosed k]
    (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))
    (hcard : (Nat.card G : k) ≠ 0)
    (hs : IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc)) :
    ∀ g : G, g ≠ 1 → ∃ t : G, Commute t g ∧ ψ t g ≠ ψ g t :=
  no_regular_of_isSimpleRing hc hcard hs

example {E : Type*} [Group E] (π : E →* G) (H : Subgroup E)
    (sur : Function.Surjective (π.comp H.subtype))
    {A : Subgroup E} (kernel : H ⊓ π.ker = A) {χ : E → kˣ}
    (w : InvariantWeight H A χ) (h : NoRegularCosets H A χ)
    (hcard : (Nat.card G : k) ≠ 0) :
    IsCentralType k G :=
  isCentralType_of_no_regular_cosets π H sur kernel w h hcard

-- Descend the scalar weight of a determinant-one extension again.
example [IsAlgClosed k] (h : IsCentralType k G) : IsCentralType k G := by
  obtain ⟨E, _, _, π, χ, sur, _, _, w, nr⟩ := h.exists_relative_lift
  have onto : Function.Surjective (π.comp (⊤ : Subgroup E).subtype) := by
    intro x
    obtain ⟨e, rfl⟩ := sur x
    exact ⟨⟨e, Subgroup.mem_top e⟩, rfl⟩
  exact isCentralType_of_no_regular_cosets π ⊤ onto (A := π.ker) (by simp) w nr h.card_ne_zero_in_field

#print axioms CatLib.ProjectiveRep.card_extension_kernel_dvd
#print axioms CatLib.ProjectiveRep.exists_kernel_weight
#print axioms CatLib.ProjectiveRep.card_extension_ne_zero
#print axioms CatLib.ProjectiveRep.no_regular_extension
#print axioms CatLib.IsCentralType.exists_relative_lift
#print axioms CatLib.ProjectiveRep.exists_basis_of_isSimpleRing
#print axioms CatLib.IsCentralType.exists_projective_basis
#print axioms CatLib.ProjectiveRep.isUnit_twisted_basis
#print axioms CatLib.ProjectiveRep.sum_conjugates_eq_zero
#print axioms CatLib.ProjectiveRep.isSimpleRing_of_twisted_basis
#print axioms CatLib.ProjectiveRep.isSimpleRing_of_no_regular
#print axioms CatLib.ProjectiveRep.no_regular_of_isSimpleRing
#print axioms CatLib.ProjectiveRep.isSimpleRing_iff_no_regular
#print axioms CatLib.ProjectiveRep.exists_relative_multiplier
#print axioms CatLib.ProjectiveRep.isCentralType_of_no_regular_cosets
