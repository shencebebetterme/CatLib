/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:25:42 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.RelativeDescent
public import CatLib.RepresentationTheory.Projective.CyclicSylowSection

/-! # Lifting central type to a fully ramified invariant character

For a projective matrix basis take the finite determinant-one extension.
The scalar action on its central kernel supplies a faithful invariant
character. A regular coset for that character would have a lift
commuting with every lift of its centralizer. The projective basis
excludes this for any nonidentity coset.
-/

public section
namespace CatLib

open Module Subgroup MulAut
open scoped commutatorElement

universe u v
variable {k : Type u} [Field k] {G : Type v} [Group G]

namespace ProjectiveRep

variable {ψ : G → G → kˣ} (X : ProjectiveRep ψ) [Nontrivial X.V]

/-- The determinant condition bounds the kernel order by divisibility,
which ensures that lifting does not introduce the field characteristic. -/
theorem card_extension_kernel_dvd :
    Nat.card X.extensionProjection.ker ∣ finrank k X.V := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := X.extensionProjection.ker)
  rw [← hz]
  apply orderOf_dvd_of_pow_eq_one
  obtain ⟨a, rfl⟩ := X.scalarLift_surjective z
  have ha : a ^ finrank k X.V = 1 := Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  rw [← map_pow, ha, map_one]

/-- Scalar action on the central kernel gives a faithful linear
character. Its values outside the kernel are immaterial. -/
theorem exists_kernel_weight :
    ∃ χ : X.specialLinearExtension → kˣ, InvariantWeight ⊤ X.extensionProjection.ker χ ∧
      ∀ z ∈ X.extensionProjection.ker, χ z = 1 → z = 1 := by
  choose χ hχ using X.extensionRepresentation_eq_smul
  let π := X.extensionProjection
  have scalar (z : X.specialLinearExtension) (hz : z ∈ π.ker) :
      X.extensionRepresentation z = (χ z : k) • (1 : End k X.V) := by
    rw [hχ, show X.extensionProjection z = 1 from hz, X.ρ_one]
  refine ⟨χ, ⟨le_top, ?_, ?_, ?_⟩, ?_⟩
  · rw [normalizer_eq_top]
  · intro x y hx hy
    have eq := map_mul X.extensionRepresentation x y
    rw [scalar _ (π.ker.mul_mem hx hy), scalar x hx, scalar y hy, smul_mul_assoc,
      mul_smul_comm, one_mul, smul_smul] at eq
    exact Units.ext (smul_left_injective k (one_ne_zero : (1 : End k X.V) ≠ 0) eq)
  · intro g x _ hx
    have comm := mem_center_iff.mp (X.extensionProjection_ker_le_center hx) g
    rw [conj_apply, comm, mul_inv_cancel_right]
  · intro z hz eq
    apply X.extension_ext
    · exact (show π z = 1 from hz).trans (map_one π).symm
    · rw [scalar z hz, eq, Units.val_one, one_smul, map_one]

variable [IsAlgClosed k] (b : Basis G k (End k X.V)) (hb : ∀ g, b g = X.ρ g)
include hb

/-- The determinant-one extension has invertible order whenever the
original group does and the operators form a projective matrix basis. -/
theorem card_extension_ne_zero (hcard : (Nat.card G : k) ≠ 0) :
    (Nat.card X.specialLinearExtension : k) ≠ 0 := by
  have ker : (Nat.card X.extensionProjection.ker : k) ≠ 0 := by
    intro eq
    obtain ⟨m, hm⟩ := X.card_extension_kernel_dvd
    apply X.finrank_ne_zero_in_field b hb
    rw [hm, Nat.cast_mul, eq, zero_mul]
  rw [← card_ker_mul_card_of_surjective X.extensionProjection_surjective, Nat.cast_mul]
  exact mul_ne_zero ker hcard

/-- The projective noncommutation test excludes all other regular cosets. -/
theorem no_regular_extension [Finite G] (hcard : (Nat.card G : k) ≠ 0)
    {χ : X.specialLinearExtension → kˣ}
    (faithful : ∀ z ∈ X.extensionProjection.ker, χ z = 1 → z = 1) :
    NoRegularCosets ⊤ X.extensionProjection.ker χ := by
  intro z _ reg
  by_contra ne
  obtain ⟨w, comm, bad⟩ := X.exists_noncommuting_extension_lift b hb hcard z ne
  have ker : ⁅w,z⁆ ∈ X.extensionProjection.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact comm
  exact bad (commutatorElement_eq_one_iff_commute.mp (faithful _ ker (reg w (mem_top _) ker)))

end ProjectiveRep

/-- Lift a group of central type in the sense of EGNO 7.12.21 to the
relative commutator criterion used by Howlett and Isaacs. -/
theorem IsCentralType.exists_relative_lift [IsAlgClosed k] [Finite G] (h : IsCentralType k G) :
    ∃ (E : Type (max u v)) (_ : Group E) (_ : Finite E) (π : E →* G) (χ : E → kˣ),
      Function.Surjective π ∧ π.ker ≤ center E ∧ (Nat.card E : k) ≠ 0 ∧
      ProjectiveRep.InvariantWeight ⊤ π.ker χ ∧ ProjectiveRep.NoRegularCosets ⊤ π.ker χ := by
  obtain ⟨ψ, X, _, b, hb⟩ := h.exists_projective_basis
  obtain ⟨χ, wt, faithful⟩ := X.exists_kernel_weight
  have card := h.card_ne_zero_in_field
  exact ⟨X.specialLinearExtension, _, inferInstance, X.extensionProjection, χ,
    X.extensionProjection_surjective, X.extensionProjection_ker_le_center,
    X.card_extension_ne_zero b hb card, wt, X.no_regular_extension b hb card faithful⟩

end CatLib
