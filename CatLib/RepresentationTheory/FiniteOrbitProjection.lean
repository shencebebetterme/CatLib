/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:55:11 +08:00
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.LinearAlgebra.Projection

/-! # Averaging projections with finite orbit (EGNO 4.12.1)

Averaging over distinct conjugates of a projection suffices for Maschke's
argument. The group may be infinite and the representation need not be
finite-dimensional.
-/

public section

namespace CatLib.RepresentationTheory

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V)

/-- The orbit sum is invariant since each group element permutes the orbit. -/
theorem fixed_orbit_sum (x : V) (fin : (Set.range (fun g : G ↦ ρ g x)).Finite) (g : G) :
    ρ g (∑ y ∈ fin.toFinset, y) = ∑ y ∈ fin.toFinset, y := by
  have stable (h : G) (y : V) (hy : y ∈ fin.toFinset) : ρ h y ∈ fin.toFinset := by
    rw [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨a, rfl⟩ := hy
    exact ⟨h * a, by simp only [map_mul, Module.End.mul_apply]⟩
  rw [map_sum]
  exact Finset.sum_bij' (fun y _ ↦ ρ g y) (fun y _ ↦ ρ g⁻¹ y)
    (stable g) (stable g⁻¹) (fun y _ ↦ ρ.inv_self_apply g y)
    (fun y _ ↦ ρ.self_inv_apply g y) (fun _ _ ↦ rfl)

variable [CharZero k]

/-- Averaging the finite conjugacy orbit of a projection gives an equivariant
projection onto the same subrepresentation. -/
theorem exists_invariant_projection_of_finite_orbit
    (U : Subrepresentation ρ) (p : Module.End k V)
    (im : ∀ x, p x ∈ U) (fix : ∀ x ∈ U, p x = x)
    (fin : (Set.range (fun g : G ↦ (ρ.linHom ρ) g p)).Finite) :
    ∃ q : Module.End k V, LinearMap.IsProj U.toSubmodule q ∧
      ∀ g : G, (ρ.linHom ρ) g q = q := by
  let s := fin.toFinset
  have hs : s.Nonempty :=
    ⟨(ρ.linHom ρ) 1 p, fin.mem_toFinset.mpr ⟨1, rfl⟩⟩
  have hn : (s.card : k) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  refine ⟨(s.card : k)⁻¹ • ∑ a ∈ s, a, ⟨?_, ?_⟩, ?_⟩
  · intro v
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    apply U.toSubmodule.smul_mem
    apply U.toSubmodule.sum_mem
    intro a ha
    obtain ⟨g, rfl⟩ := fin.mem_toFinset.mp ha
    exact U.apply_mem_toSubmodule g (im _)
  · intro v hv
    have hf (a : Module.End k V) (ha : a ∈ s) : a v = v := by
      obtain ⟨g, rfl⟩ := fin.mem_toFinset.mp ha
      change ρ g (p (ρ g⁻¹ v)) = v
      rw [fix _ (U.apply_mem_toSubmodule g⁻¹ hv), ρ.self_inv_apply]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl hf,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn]
  · intro g
    rw [map_smul, fixed_orbit_sum (ρ.linHom ρ) p fin g]

/-- A subrepresentation admitting a projection with finite orbit has
a complementary subrepresentation. -/
theorem exists_complement_of_finite_orbit
    (U : Subrepresentation ρ) (p : Module.End k V)
    (im : ∀ x, p x ∈ U) (fix : ∀ x ∈ U, p x = x)
    (fin : (Set.range (fun g : G ↦ (ρ.linHom ρ) g p)).Finite) :
    ∃ W : Subrepresentation ρ, IsCompl U W := by
  obtain ⟨q, hq, hfix⟩ := exists_invariant_projection_of_finite_orbit ρ U p im fix fin
  let W : Subrepresentation ρ := {
    toSubmodule := LinearMap.ker q
    apply_mem_toSubmodule := by
      intro g v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← hfix g, Representation.linHom_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, ρ.inv_self_apply, hv, map_zero] }
  refine ⟨W, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply Subrepresentation.toSubmodule_injective
    exact hq.isCompl.inf_eq_bot
  · apply Subrepresentation.toSubmodule_injective
    exact hq.isCompl.sup_eq_top

end CatLib.RepresentationTheory
