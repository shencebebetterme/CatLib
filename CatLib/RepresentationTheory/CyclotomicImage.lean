/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.RepresentationTheory.FiniteCongruence
public import CatLib.NumberTheory.CyclotomicNormBounds
public import CatLib.NumberTheory.IntegralNormCongruence
public import Mathlib.Data.ZMod.QuotientRing

/-! # Finite images from cyclotomic matrix coefficients
-/

@[expose] public section
noncomputable section
open CatLib CatLib.CyclotomicMean Filter
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {X : Set V} {Λ : Set (V →ₗ[ℂ] ℂ)}

/-- Finiteness from bounded conjugates. The bound can depend on each
coefficient separately. -/
theorem LinearEquiv.finite_of_cyclotomic_bound (hn : 0 < n)
    (hX : Submodule.span ℂ X = ⊤) (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (S : Set (V ≃ₗ[ℂ] V))
    (h : ∀ x ∈ X, ∀ ℓ ∈ Λ, ∃ b : ℝ, ∀ g ∈ S, ℓ (g x) ∈ R n ∧
      ∀ σ : CatLib.CyclotomicMean.Aut, ‖σ (ℓ (g x))‖ ≤ b) :
    S.Finite := by
  apply LinearEquiv.finite_of_finite_coefficients_on hX hΛ
  intro x hx ℓ hℓ
  obtain ⟨b,hb⟩ := h x hx ℓ hℓ
  exact (finite_of_conjugates_le hn b).subset (Set.image_subset_iff.mpr hb)

/-- For an integral squared length its bound need only hold in ℂ. -/
theorem LinearEquiv.finite_of_cyclotomic_norm_sq_le (hn : 0 < n)
    (hX : Submodule.span ℂ X = ⊤) (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (S : Set (V ≃ₗ[ℂ] V))
    (h : ∀ x ∈ X, ∀ ℓ ∈ Λ, ∃ b : ℝ, ∀ g ∈ S, ℓ (g x) ∈ R n ∧
      ∃ m : ℤ, ‖ℓ (g x)‖ ^ 2 = m ∧ (m : ℝ) ≤ b) :
    S.Finite := by
  apply LinearEquiv.finite_of_finite_coefficients_on hX hΛ
  intro x hx ℓ hℓ
  obtain ⟨b,hb⟩ := h x hx ℓ hℓ
  exact (finite_of_norm_sq_le hn b).subset (Set.image_subset_iff.mpr hb)

/-- The squared norms need no global bound when they are powers of
one integer. The tests are taken on the stable spanning set. -/
theorem MonoidHom.finite_range_of_cyclotomic_norm_sq_pow {G : Type*} [Group G]
    (ρ : G →* (V ≃ₗ[ℂ] V)) (hn : 0 < n) {p : ℤ} (hp : 2 ≤ p)
    (hX : Submodule.span ℂ X = ⊤) (hs : ∀ g, ρ g '' X = X)
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (h : ∀ x ∈ X, ∀ ℓ ∈ Λ, ℓ x ∈ R n ∧ ∃ m : ℕ, ‖ℓ x‖ ^ 2 = (p : ℝ) ^ m) :
    (Set.range ρ).Finite := by
  refine ρ.finite_range_of_local_coefficients hX hs hΛ (ring_fg hn)
    (fun x hx ℓ hℓ => (h x hx ℓ hℓ).1) (p ^ ·) ?_ ?_
  · intro e
    have : NeZero (p ^ e).natAbs := ⟨Int.natAbs_ne_zero.mpr (pow_ne_zero e (by omega))⟩
    exact Finite.of_injective _ (Int.quotientSpanEquivZMod (p^e)).injective
  intro x hx ℓ hℓ
  obtain ⟨ha,m,hm⟩ := h x hx ℓ hℓ
  filter_upwards [eventually_gt_atTop m] with e he
  refine (finite_of_norm_sq_le hn ((p : ℝ)^m)).subset ?_
  rintro _ ⟨⟨y,hy,rfl⟩,u,hu,eu⟩
  obtain ⟨hb,t,ht⟩ := h y hy ℓ hℓ
  rw [zsmul_eq_mul] at eu
  have eq := norm_sq_eq_of_pow_congruent hp (integral hn hb) (integral hn ha)
    (integral hn hu) he eu ht hm
  exact ⟨hb,p^m,by rw [eq,hm,Int.cast_pow],by simp⟩
