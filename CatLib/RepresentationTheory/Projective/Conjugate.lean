/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:41:42 +08:00
-/
module

public import CatLib.GroupTheory.SubgroupAlgebraCochain
public import CatLib.RepresentationTheory.Projective.Basic

/-! # Conjugate subgroup multipliers (EGNO 7.12.24)

Conjugation transports the subgroup, while a scalar cochain identifies
the two multipliers modulo coboundaries. The relation itself makes sense
before any cocycle or normalization hypotheses are imposed.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]
    {H K L : Subgroup G}

/-- The pairs `(H,ψ)` and `(K,χ)` agree after conjugation in the ambient
group and a change of projective lifts. -/
def Conjugate (ψ : H → H → kˣ) (χ : K → K → kˣ) : Prop :=
  ∃ (x : G) (e : H ≃* K) (a : H → kˣ),
    (∀ g : H, (e g).val = x * g.val * x⁻¹) ∧
    ∀ g h, ψ g h * a (g * h) = a g * a h * χ (e g) (e h)

namespace Conjugate

@[refl] theorem refl (ψ : H → H → kˣ) : Conjugate ψ ψ :=
  ⟨1, MulEquiv.refl H, fun _ => 1, by simp, by simp⟩

variable {ψ : H → H → kˣ} {χ : K → K → kˣ} {θ : L → L → kˣ}

/-- Inverting the change of lifts requires pulling the inverse cochain back
along the inverse group isomorphism. -/
theorem inverse_cochain (e : H ≃* K) (a : H → kˣ)
    (ha : ∀ g h, ψ g h * a (g * h) = a g * a h * χ (e g) (e h)) :
    ∀ g h, χ g h * (a (e.symm (g * h)))⁻¹ =
      (a (e.symm g))⁻¹ * (a (e.symm h))⁻¹ * ψ (e.symm g) (e.symm h) := by
  intro g h
  obtain ⟨g, rfl⟩ := e.surjective g
  obtain ⟨h, rfl⟩ := e.surjective h
  simp only [map_mul, MulEquiv.symm_apply_apply]
  apply mul_left_cancel (a := a g * a h)
  rw [← mul_assoc, ← ha, mul_inv_cancel_right, ← mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]

theorem symm (hc : Conjugate ψ χ) : Conjugate χ ψ := by
  obtain ⟨x, e, a, he, ha⟩ := hc
  refine ⟨x⁻¹, e.symm, fun g => (a (e.symm g))⁻¹, ?_, ?_⟩
  · intro g
    obtain ⟨g, rfl⟩ := e.surjective g
    simp only [MulEquiv.symm_apply_apply, he, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul,
      inv_mul_cancel_right]
  · exact inverse_cochain e a ha

theorem trans (hc : Conjugate ψ χ) (hd : Conjugate χ θ) : Conjugate ψ θ := by
  obtain ⟨x, e, a, he, ha⟩ := hc
  obtain ⟨y, f, b, hf, hb⟩ := hd
  refine ⟨y * x, e.trans f, fun g => a g * b (e g), ?_, ?_⟩
  · intro g
    simp only [MulEquiv.trans_apply, hf, he, mul_inv_rev, mul_assoc]
  · intro g h
    rw [← mul_assoc, ha, mul_assoc, map_mul, hb]
    simp only [MulEquiv.trans_apply]
    ac_rfl

end Conjugate
end CatLib.ProjectiveRep
