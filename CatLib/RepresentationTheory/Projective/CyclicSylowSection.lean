/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:48:26 +08:00
-/
module

public import CatLib.GroupTheory.CyclicSylowTransfer
public import CatLib.RepresentationTheory.Projective.Centralizer

/-!
# Cyclic Sylow subgroups of perfect sections

In the final step of Howlett and Isaacs, *On groups of central type*,
Theorem 7.3, the perfect section can be taken modulo a normal subgroup
of order prime to p. For a cyclic Sylow subgroup, transfer inside the
preimage of a single component suffices. This avoids any assumption
on its outer automorphism group.
-/

public section
namespace CatLib

open Subgroup Module

universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] [IsAlgClosed k]

/-- Lift the projective noncommutation criterion to the finite central
extension. Only the projection of the chosen element has to be nontrivial. -/
theorem ProjectiveRep.exists_noncommuting_extension_lift {ψ : G → G → kˣ}
    (X : ProjectiveRep ψ) [Nontrivial X.V] (b : Basis G k (End k X.V))
    (hb : ∀ g, b g = X.ρ g) (hcard : (Nat.card G : k) ≠ 0)
    (z : X.specialLinearExtension) (hz : X.extensionProjection z ≠ 1) :
    ∃ w : X.specialLinearExtension, Commute (X.extensionProjection w) (X.extensionProjection z) ∧
      ¬ Commute w z := by
  obtain ⟨t, ht, hn⟩ := X.exists_noncommuting_lift b hb hcard _ hz
  obtain ⟨w, rfl⟩ := X.extensionProjection_surjective t
  refine ⟨w, mem_centralizer_singleton_iff.mp ht, fun h => hn ?_⟩
  have c := h.map X.extensionRepresentation
  obtain ⟨a, ha⟩ := X.extensionRepresentation_eq_smul w
  obtain ⟨d, hd⟩ := X.extensionRepresentation_eq_smul z
  rw [ha, hd] at c
  have e := (c.smul_left (a : k)⁻¹).smul_right (d : k)⁻¹
  rwa [inv_smul_smul₀ a.ne_zero, inv_smul_smul₀ d.ne_zero] at e

namespace IsCentralType

open CyclicSylow

/-- A perfect section satisfying Mₚ at a prime divisor cannot have its
distinct conjugates intersecting only in the p′-kernel of the section.
This applies to the preimage of one simple component of a quotient. -/
theorem excludes_sylow_section (h : IsCentralType k G) (E : Subgroup G)
    {S : Type*} [Group S] [Finite S] [Group.IsPerfect S]
    (f : E →* S) (sur : Function.Surjective f)
    (conj : ∀ y : G, E.map (MulAut.conj y) = E ∨
      ∀ x : E, (x : G) ∈ E.map (MulAut.conj y) → f x = 1)
    {p : ℕ} [Fact p.Prime] (mp : SatisfiesMp.{max u v} S p)
    (d : p ∣ Nat.card S) (cop : ¬ p ∣ Nat.card f.ker) : False := by
  obtain ⟨ψ, X, _, b, hb⟩ := h.exists_projective_basis
  let π := X.extensionProjection
  let H := E.comap π
  let r : H →* E := π.subgroupComap E
  let q := f.comp r
  have onto : Function.Surjective q :=
    sur.comp (π.subgroupComap_surjective E X.extensionProjection_surjective)
  have central (z : H) (e : π z = 1) : z ∈ center H := by
    have hz := X.extensionProjection_ker_le_center (MonoidHom.mem_ker.mpr e)
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp hz y)
  -- A p-element in ker(q) maps trivially to E because the kernel
  -- of f has order prime to p. Thus it lies in the original center.
  have cent : ∀ z : H, q z = 1 → ∀ n : ℕ, z ^ p ^ n = 1 → z ∈ center H := by
    intro z ez n hn
    have e : r z = 1 := eq_one_of_coprime cop (MonoidHom.mem_ker.mpr ez)
      (a := n) (by rw [← map_pow, hn, map_one])
    exact central z (congrArg E.subtype e)
  -- Choose a derived p-element over a nonidentity element of S.
  obtain ⟨P⟩ := Sylow.nonempty (G := S) (p := p)
  obtain ⟨x, hx, nx, n, hn⟩ := exists_derived_lift q onto P d
  have ne : π x ≠ 1 := by
    intro e
    exact nx ((congrArg f (show r x = 1 from Subtype.ext e)).trans (map_one f))
  obtain ⟨w, c, nc⟩ := X.exists_noncommuting_extension_lift b hb h.card_ne_zero_in_field x ne
  -- A centralizer of the projection of x must normalize E. Otherwise
  -- its conjugate would meet E at a point with nontrivial image in S.
  have ce : π w * π x * (π w)⁻¹ = π x := by rw [c.eq, mul_inv_cancel_right]
  have nw : π w ∈ normalizer E := mem_normalizer_iff_map_conj_eq.mpr
    ((conj (π w)).resolve_right fun h' => nx (h' (r x) ⟨π x, x.2, ce⟩))
  let y : normalizer H := ⟨w, le_normalizer_comap π nw⟩
  let a := H.normalizerMonoidHom y
  have hx' : π (a x * x⁻¹ : H) = 1 := by
    change π (w * (x : X.specialLinearExtension) * w⁻¹ * (x : X.specialLinearExtension)⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ce, mul_inv_cancel]
  have eq : q (a x * x⁻¹) = 1 :=
    (congrArg f (show r (a x * x⁻¹) = 1 from Subtype.ext hx')).trans (map_one f)
  have e := congrArg H.subtype (mp.fixed_of_discrepancy q onto cent hx hn a eq (central _ hx'))
  exact nc (eq_mul_inv_iff_mul_eq.mp e.symm).symm

/-- A perfect section with cyclic Sylow p-subgroup cannot have its
distinct conjugates intersecting only in the p′-kernel of the section.
This applies to the preimage of one simple component of a quotient. -/
theorem excludes_cyclic_sylow_section (h : IsCentralType k G) (E : Subgroup G)
    {S : Type*} [Group S] [Finite S] [Group.IsPerfect S]
    (f : E →* S) (sur : Function.Surjective f)
    (conj : ∀ y : G, E.map (MulAut.conj y) = E ∨
      ∀ x : E, (x : G) ∈ E.map (MulAut.conj y) → f x = 1)
    {p : ℕ} [Fact p.Prime] (P : Sylow p S) [IsCyclic P]
    (d : p ∣ Nat.card S) (cop : ¬ p ∣ Nat.card f.ker) : False := by
  exact h.excludes_sylow_section E f sur conj (SatisfiesMp.of_cyclic P) d cop

/-- The cyclic Sylow exclusion for a perfect component, with no
condition on the order of its outer automorphism group. -/
theorem excludes_cyclic_sylow_component (h : IsCentralType k G) (E : Subgroup G)
    [Group.IsPerfect E]
    (conj : ∀ y : G, E.map (MulAut.conj y) = E ∨ Disjoint E (E.map (MulAut.conj y)))
    {p : ℕ} [Fact p.Prime] (P : Sylow p E) [IsCyclic P] (d : p ∣ Nat.card E) : False := by
  refine h.excludes_cyclic_sylow_section E (MonoidHom.id E) Function.surjective_id
    (fun y => (conj y).imp_right ?_) P d ?_
  · intro dis x hx
    exact Subtype.ext (Subgroup.disjoint_def.mp dis x.2 hx)
  · simpa using (Fact.out : p.Prime).not_dvd_one

end IsCentralType
end CatLib
