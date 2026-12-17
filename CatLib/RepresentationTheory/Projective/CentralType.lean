/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:01:54 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CentralExtension
public import CatLib.RepresentationTheory.Projective.Nondegenerate
public import Mathlib.GroupTheory.Solvable

/-! # EGNO 7.12.23, reduction to ordinary groups of central type

EGNO, p. 160, footnote 5 uses the quotient by the center of the group in
R. B. Howlett and I. M. Isaacs, *On groups of central type*, Math. Z. 179
(1982), 555–569. For the ordinary irreducible-degree formulation see also
B. Sambale, *Groups of p-central type*, §1.

A nondegenerate multiplier gives a basis of a matrix algebra. The
determinant-one lifts of that basis form a finite group. Its kernel over the
original group is exactly its center, and the ordinary representation on the
column space is faithful and irreducible, with degree squared equal to the
index of the center. This is the reduction to the group-theoretic theorem,
whose classification-dependent part is separate.
-/

public section
namespace CatLib
open Module

universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]

namespace ProjectiveRep
variable {ψ : G → G → kˣ} (X : ProjectiveRep ψ)
    (b : Basis G k (End k X.V)) (hb : ∀ g, b g = X.ρ g)

include b hb

/-- Linear independence of the projective lifts separates points of the
ordinary lift group. -/
theorem extensionRepresentation_injective :
    Function.Injective X.extensionRepresentation := by
  classical
  intro z w h
  apply X.extension_ext _ h
  by_contra hn
  obtain ⟨a, ha⟩ := X.extensionRepresentation_eq_smul z
  obtain ⟨c, hc⟩ := X.extensionRepresentation_eq_smul w
  rw [ha, hc, ← hb, ← hb] at h
  have he := congrArg (fun f ↦ b.repr f (X.extensionProjection z)) h
  simp [Ne.symm hn] at he

variable [Nontrivial X.V] [IsAlgClosed k]

/-- The lifts of the projective basis span every endomorphism. -/
theorem span_range_extensionRepresentation :
    Submodule.span k (Set.range X.extensionRepresentation) = ⊤ := by
  rw [eq_top_iff, ← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  obtain ⟨z, rfl⟩ := X.extensionProjection_surjective g
  obtain ⟨a, ha⟩ := X.extensionRepresentation_eq_smul z
  have h : X.extensionRepresentation z ∈ Submodule.span k (Set.range X.extensionRepresentation) :=
    Submodule.subset_span ⟨z, rfl⟩
  rw [ha] at h
  rw [hb]
  have hu := (Submodule.span k (Set.range X.extensionRepresentation)).smul_mem (a : k)⁻¹ h
  rw [inv_smul_smul₀ a.ne_zero] at hu
  exact hu

/-- Every nonzero invariant subspace is stable under all endomorphisms, so
it contains every vector. -/
theorem extensionRepresentation_irreducible :
    X.extensionRepresentation.IsIrreducible := by
  have : Nontrivial (Subrepresentation X.extensionRepresentation) := by
    refine ⟨⊤, ⊥, fun h ↦ ?_⟩
    exact top_ne_bot (α := Submodule k X.V) (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro U hU
  have hU' : U.toSubmodule ≠ ⊥ := fun e ↦ hU (Subrepresentation.toSubmodule_injective e)
  obtain ⟨v, hv, hv0⟩ := U.toSubmodule.ne_bot_iff.mp hU'
  have h (T : End k X.V) : T v ∈ U.toSubmodule := by
    have hT : T ∈ Submodule.span k (Set.range X.extensionRepresentation) := by
      rw [X.span_range_extensionRepresentation b hb]; exact Submodule.mem_top
    induction hT using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨z, rfl⟩ := hf
      exact U.apply_mem_toSubmodule z hv
    | zero => exact U.toSubmodule.zero_mem
    | add f g _ _ hf hg => exact U.toSubmodule.add_mem hf hg
    | smul r f _ hf => exact U.toSubmodule.smul_mem r hf
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.eq_top_iff'.mpr
  intro w
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv0
  simpa [hφ] using h (φ.smulRight w)

/-- A central lift acts by a scalar. Only the lift above the identity can do so
since different basis elements span different lines. -/
theorem extensionProjection_ker_eq_center :
    X.extensionProjection.ker = Subgroup.center X.specialLinearExtension := by
  classical
  apply le_antisymm X.extensionProjection_ker_le_center
  intro z hz
  have hc : X.extensionRepresentation z ∈ Subalgebra.center k (End k X.V) := by
    apply Subalgebra.mem_center_iff.mpr
    intro T
    have hT : T ∈ Submodule.span k (Set.range X.extensionRepresentation) := by
      rw [X.span_range_extensionRepresentation b hb]; exact Submodule.mem_top
    induction hT using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, rfl⟩ := hf
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz w]
    | zero => rw [zero_mul, mul_zero]
    | add f g _ _ hf hg => rw [add_mul, mul_add, hf, hg]
    | smul r f _ hf => rw [smul_mul_assoc, mul_smul_comm, hf]
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hc
  obtain ⟨c, hc⟩ := hc
  obtain ⟨a, ha⟩ := X.extensionRepresentation_eq_smul z
  rw [ha, Algebra.algebraMap_eq_smul_one, ← X.ρ_one, ← hb, ← hb] at hc
  change X.extensionProjection z = 1
  by_contra hn
  have he := congrArg (fun f ↦ b.repr f (X.extensionProjection z)) hc.symm
  simp [Ne.symm hn] at he

end ProjectiveRep

variable [Finite G] [IsAlgClosed k]

/-- The nondegenerate twisted algebra gives projective operators which are
a basis of the full endomorphism algebra on their irreducible column space,
with the prescribed multiplier. -/
theorem ProjectiveRep.exists_basis_of_isSimpleRing {ψ : G → G → kˣ}
    (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))
    (hs : IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc)) :
    ∃ (X : ProjectiveRep ψ) (_ : Nontrivial X.V)
      (b : Basis G k (End k X.V)), ∀ g, b g = X.ρ g := by
  let := Fintype.ofFinite G
  let A := TwistedActionAlgebra.algebra _ _ hc
  let a := TwistedActionAlgebra.basis _ _ hc
  let : FiniteDimensional k A := Module.Finite.of_basis a
  obtain ⟨n, hn, ⟨i⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k A
  let e : A ≃ₐ[k] End k (Fin n → k) := i.trans Matrix.toLinAlgEquiv'
  let X : ProjectiveRep ψ := {
    V := ModuleCat.of k (Fin n → k)
    ρ := fun g ↦ e (a ((), g))
    ρ_one := by
      have h1 : a ((), 1) = 1 := by
        simpa using TwistedActionAlgebra.sum_basis_one _ _ hc
      rw [h1, map_one]
    ρ_mul := by
      intro g h
      have hm : a ((),g) * a ((),h) = (ψ g h : k) • a ((),g * h) := by
        simpa only [Subsingleton.elim ((1 : G →* Equiv.Perm Unit) g⁻¹ ()) (), ite_true] using
          TwistedActionAlgebra.basis_mul _ _ hc ((),g) ((),h)
      rw [← map_mul, hm, map_smul] }
  let r : Unit × G ≃ G := ⟨Prod.snd, fun g ↦ ((),g), fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨X, inferInstanceAs (Nontrivial (Fin n → k)),
    (a.reindex r).map e.toLinearEquiv, ?_⟩
  intro g
  rw [Basis.map_apply, Basis.reindex_apply]
  rfl

namespace IsCentralType

/-- A group of central type has a projective representation whose
operators form a basis of its endomorphism algebra. -/
theorem exists_projective_basis (h : IsCentralType k G) :
    ∃ (ψ : G → G → kˣ) (X : ProjectiveRep ψ) (_ : Nontrivial X.V)
      (b : Basis G k (End k X.V)), ∀ g, b g = X.ρ g := by
  obtain ⟨ψ, hc, hs⟩ := h
  exact ⟨ψ, ProjectiveRep.exists_basis_of_isSimpleRing hc hs⟩

/-- EGNO 7.12.23, footnote 5. The group in EGNO is the quotient by the cyclic
center of a finite group of central type in the ordinary character-theoretic
sense. -/
theorem exists_cyclic_central_extension (h : IsCentralType k G) :
    ∃ (E : Type (max u v)) (_ : Group E) (_ : Finite E) (π : E →* G),
      Function.Surjective π ∧ π.ker = Subgroup.center E ∧ IsCyclic (Subgroup.center E) ∧
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
        (ρ : Representation k E V), Function.Injective ρ ∧ ρ.IsIrreducible ∧
        (Subgroup.center E).index = (finrank k V) ^ 2 := by
  let := Fintype.ofFinite G
  obtain ⟨ψ, X, _, b, hb⟩ := h.exists_projective_basis
  have hc := X.extensionProjection_ker_eq_center b hb
  refine ⟨X.specialLinearExtension, inferInstance, inferInstance, X.extensionProjection,
    X.extensionProjection_surjective, hc, ?_, X.V, inferInstance, inferInstance,
    inferInstance, X.extensionRepresentation, X.extensionRepresentation_injective b hb,
    X.extensionRepresentation_irreducible b hb, ?_⟩
  · rw [← hc]; infer_instance
  · rw [← hc, Subgroup.index_ker, X.extensionProjection.range_eq_top_of_surjective
      X.extensionProjection_surjective, Subgroup.card_top, Nat.card_eq_fintype_card,
      ← Module.finrank_eq_card_basis b, pow_two]
    exact Module.finrank_linearMap k k X.V X.V

end IsCentralType
end CatLib
