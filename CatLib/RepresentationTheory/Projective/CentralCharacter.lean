/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:05:26 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CentralType
public import Mathlib.RepresentationTheory.Character

/-! # The character of the central extension in EGNO 7.12.23

The coefficient of the identity in a projective basis is a normalized
tracial functional. In a full endomorphism algebra every such functional
is a scalar multiple of the usual trace, by exchanging two rank-one factors.
In particular the degree is invertible in the field, even in positive
characteristic, and the ordinary character vanishes precisely off the center.
-/

public section
namespace CatLib

open Module

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- A cyclic linear functional on a full endomorphism algebra is a scalar
multiple of the trace, in any characteristic. -/
theorem exists_smul_trace_of_cyclic [FiniteDimensional k V] [Nontrivial V]
    (χ : End k V →ₗ[k] k) (hχ : ∀ S T, χ (S * T) = χ (T * S)) :
    ∃ c : k, ∀ T : End k V, χ T = c * LinearMap.trace k V T := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hu
  refine ⟨χ (f.smulRight u), ?_⟩
  have hr (φ : V →ₗ[k] k) (w : V) :
      χ (φ.smulRight w) = χ (f.smulRight u) * LinearMap.trace k V (φ.smulRight w) := by
    have h₁ : f.smulRight w * φ.smulRight u = φ.smulRight w := by
      ext x
      simp [End.mul_apply, hf]
    have h₂ : φ.smulRight u * f.smulRight w = φ w • f.smulRight u := by
      ext x
      simp [End.mul_apply, smul_smul, mul_comm]
    have h := hχ (f.smulRight w) (φ.smulRight u)
    rw [h₁, h₂, map_smul, smul_eq_mul, mul_comm] at h
    rw [LinearMap.trace_smulRight, h]
  intro T
  let b := Module.finBasis k V
  have he : (∑ i, (b.coord i).smulRight (T (b i))) = T := by
    ext v
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Basis.coord_apply,
      ← map_smul, ← map_sum, b.sum_repr]
  rw [← he, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hr _ _

namespace ProjectiveRep
variable {ψ : G → G → kˣ} (X : ProjectiveRep ψ)
    (b : Basis G k (End k X.V)) (hb : ∀ g, b g = X.ρ g)

include hb

/-- The coefficient of the identity in the twisted group basis is cyclic. -/
theorem coord_one_mul_comm (S T : End k X.V) :
    b.coord 1 (S * T) = b.coord 1 (T * S) := by
  classical
  have h (g r : G) : b.coord 1 (b g * b r) = b.coord 1 (b r * b g) := by
    rw [hb, hb, X.ρ_mul, X.ρ_mul, ← hb, ← hb, map_smul, map_smul]
    by_cases hgr : g * r = 1
    · have hr : r * g = 1 := mul_eq_one_comm.mp hgr
      have he : (ψ g r : k) = ψ r g := by
        have ha := mul_assoc (X.ρ g) (X.ρ r) (X.ρ g)
        rw [X.ρ_mul, X.ρ_mul r g, hgr, hr, X.ρ_one, smul_mul_assoc, one_mul,
          mul_smul_comm, mul_one] at ha
        have hu := congrArg (fun a ↦ b.repr a g) ha
        simpa [← hb] using hu
      rw [hgr, hr, he]
    · have hr : r * g ≠ 1 := mt mul_eq_one_comm.mpr hgr
      simp [Basis.coord_apply, hgr, hr]
  have hs : S ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hs using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    have ht : T ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem f hf => obtain ⟨r, rfl⟩ := hf; exact h g r
    | zero => rw [mul_zero, zero_mul]
    | add f g _ _ hf hg => rw [add_mul, mul_add, map_add, map_add, hf, hg]
    | smul c f _ hf => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hf]
  | zero => rw [mul_zero, zero_mul]
  | add f g _ _ hf hg => rw [add_mul, mul_add, map_add, map_add, hf, hg]
  | smul c f _ hf => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hf]

variable [Nontrivial X.V]

/-- The trace of each basis element is the dimension at the identity and
zero elsewhere. -/
theorem trace_eq_finrank_mul_coord_one (T : End k X.V) :
    LinearMap.trace k X.V T = (finrank k X.V : k) * b.coord 1 T := by
  obtain ⟨c, hc⟩ := exists_smul_trace_of_cyclic (b.coord 1) (X.coord_one_mul_comm b hb)
  have h1 : (finrank k X.V : k) * c = 1 := by
    rw [mul_comm, ← LinearMap.trace_one, ← hc, ← X.ρ_one, ← hb]
    simp [Basis.coord_apply]
  rw [hc, ← mul_assoc, h1, one_mul]

theorem finrank_ne_zero_in_field : (finrank k X.V : k) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_smul_trace_of_cyclic (b.coord 1) (X.coord_one_mul_comm b hb)
  intro h0
  have h := hc 1
  rw [LinearMap.trace_one, h0, mul_zero, ← X.ρ_one, ← hb] at h
  simp [Basis.coord_apply] at h

/-- The faithful ordinary irreducible character is nonzero precisely on
the center of the extension. -/
theorem character_extensionRepresentation_ne_zero_iff [IsAlgClosed k]
    (z : X.specialLinearExtension) :
    X.extensionRepresentation.character z ≠ 0 ↔ z ∈ Subgroup.center X.specialLinearExtension := by
  classical
  obtain ⟨a, ha⟩ := X.extensionRepresentation_eq_smul z
  rw [Representation.character, X.trace_eq_finrank_mul_coord_one b hb, ha,
    ← hb, map_smul, ← X.extensionProjection_ker_eq_center b hb, MonoidHom.mem_ker]
  by_cases hz : X.extensionProjection z = 1 <;>
    simp [Basis.coord_apply, X.finrank_ne_zero_in_field b hb, smul_eq_mul, hz]

end ProjectiveRep

/-- A multiplier cannot be nondegenerate if the characteristic divides the
group order. This conclusion follows from simplicity of the twisted algebra. -/
theorem IsCentralType.card_ne_zero_in_field [Finite G] [IsAlgClosed k]
    (h : IsCentralType k G) : (Nat.card G : k) ≠ 0 := by
  let := Fintype.ofFinite G
  obtain ⟨ψ, X, _, b, hb⟩ := h.exists_projective_basis
  have hn := X.finrank_ne_zero_in_field b hb
  rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis b,
    Module.finrank_linearMap, Nat.cast_mul]
  exact mul_ne_zero hn hn

end CatLib
