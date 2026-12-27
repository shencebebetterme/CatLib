/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:37:58 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantBlock
public import CatLib.RepresentationTheory.CyclotomicImage
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Cyclotomic finiteness tests for projective representations
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep
open scoped Pointwise

section
variable {G k : Type*} [Group G] [Field k] {ψ : G → G → kˣ} (X : ProjectiveRep ψ)

/-- Projective action on a line or zero space is trivial. -/
theorem conjugation_eq_one_of_finrank_le_one (hd : Module.finrank k X.V ≤ 1) (g : G) :
    X.conjugation X g = 1 := by
  rw [← pow_one (X.conjugation X g), X.conjugation_pow_eq_one_iff, pow_one]
  rcases Nat.eq_zero_or_pos (Module.finrank k X.V) with h|h
  · have : Subsingleton X.V := Module.finrank_zero_iff.mp h
    exact ⟨0,LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  · exact (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (by omega) (X.ρ g)).exists

/-- A finite set of lifts suffices. Neither family of lifts needs to
form a linear representation. -/
theorem finite_image_of_representatives {S : Set (X.V ≃ₗ[k] X.V)} (hS : S.Finite)
    (h : ∀ g, ∃ T ∈ S, ∃ c : kˣ, ∀ x, T x = (c : k) • X.ρ g x) :
    (Set.range (X.conjugation X)).Finite := by
  refine (hS.image (fun T => (T.arrowCongr T).toLinearMap)).subset ?_
  rintro _ ⟨g,rfl⟩
  obtain ⟨T,hT,c,hc⟩ := h g
  refine ⟨T,hT,LinearMap.ext fun f => LinearMap.ext fun v => ?_⟩
  obtain ⟨x,rfl⟩ := T.surjective v
  change T (f (T.symm (T x))) = X.conjugateMap X g f (T x)
  rw [LinearEquiv.symm_apply_apply,hc,hc,map_smul,X.conjugateMap_apply]

end

variable {G : Type*} [Group G] {ψ : G → G → ℂˣ} (X : ProjectiveRep ψ)
    {n : ℕ} {S : Set X.V} {Λ : Set (X.V →ₗ[ℂ] ℂ)}

open CyclotomicMean

/-- Bounded integer squared norms can be checked directly on a chosen
family of representatives, allowing a separate bound for each pairing. -/
theorem finite_image_of_cyclotomic_norm_sq_le (hn : 0 < n)
    (hS : Submodule.span ℂ S = ⊤)
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0) (T : G → (X.V ≃ₗ[ℂ] X.V))
    (hT : ∀ g, ∃ c : ℂˣ, ∀ x, T g x = (c : ℂ) • X.ρ g x)
    (hb : ∀ x ∈ S, ∀ ℓ ∈ Λ, ∃ b : ℝ, ∀ g, ℓ (T g x) ∈ R n ∧
      ∃ m : ℤ, ‖ℓ (T g x)‖ ^ 2 = m ∧ (m : ℝ) ≤ b) :
    (Set.range (X.conjugation X)).Finite := by
  refine X.finite_image_of_representatives (S := Set.range T) ?_
    fun g => ⟨T g,Set.mem_range_self g,hT g⟩
  apply LinearEquiv.finite_of_cyclotomic_norm_sq_le hn hS hΛ
  intro x hx ℓ hℓ
  obtain ⟨b,hb⟩ := hb x hx ℓ hℓ
  exact ⟨b,Set.forall_mem_range.mpr hb⟩

/-- The congruence criterion requires the spanning set to be preserved
after rescaling. It applies to the entire stabilizer of that set. -/
theorem finite_image_of_cyclotomic_norm_sq_pow (hn : 0 < n) {p : ℤ} (hp : 2 ≤ p)
    (hS : Submodule.span ℂ S = ⊤)
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (hT : ∀ g, ∃ T : X.V ≃ₗ[ℂ] X.V, T '' S = S ∧ ∃ c : ℂˣ, ∀ x, T x = (c : ℂ) • X.ρ g x)
    (hb : ∀ x ∈ S, ∀ ℓ ∈ Λ, ℓ x ∈ R n ∧ ∃ m : ℕ, ‖ℓ x‖ ^ 2 = (p : ℝ) ^ m) :
    (Set.range (X.conjugation X)).Finite := by
  let H := MulAction.stabilizer (X.V ≃ₗ[ℂ] X.V) S
  have he (g : H) : H.subtype g '' S = S := g.property
  refine X.finite_image_of_representatives
    (H.subtype.finite_range_of_cyclotomic_norm_sq_pow hn hp hS he hΛ hb) ?_
  intro g
  obtain ⟨T,hT,c,hc⟩ := hT g
  exact ⟨T,⟨⟨T,hT⟩,rfl⟩,c,hc⟩

end CatLib.ProjectiveRep
