/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:16:48 +08:00
-/
module

public import CatLib.Models.SlTwo.CombSeed
public import CatLib.Models.SlTwo.CombLevel
public import CatLib.RepresentationTheory.Projective.CyclicExpansion

/-! # Infinite projective order from paired-path trace polynomials
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Comb
open scoped LaurentPolynomial
open BandedFamily CyclicExpansion Filter Module

variable {g j : ℕ} {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} {G : Type*} [Group G]

/-- A nonzero nonunit trace polynomial forces infinite projective order
in the paired-path model. At the limit parameter, a map from the span of
the vectors must detect periodic kernels with vacuum dimension growth.
At quantum levels the action need only be known in the interior. -/
theorem eventually_infinite_order {W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (hg : 2 ≤ g) (hj : Even j) (hj' : 0 < j)
    (h : IsCyclicExpansion t P) (h₀ : P ≠ 0) (h₁ : ¬ IsUnit P)
    (e : (CombIndex g → ℤ) → Fin (j+1) → W)
    (u : List (BandedFamily (CombIndex g) (Fin (j+1)) × Module.End ℂ W))
    (Λ : W →ₗ[ℂ] V) (w b : ℕ)
    (hi : ∀ r : ℕ, LinearIndepOn ℂ (Function.uncurry e)
      {x | IsInterior j r w x.1})
    (hu : ∀ p ∈ u, ∀ r σ, IsInterior j r w σ → p.1.ActsInLimit (-1) e p.2 σ)
    (hΛ : DetectsPeriodicKernel Λ e (u.map Prod.snd).prod w b)
    (k : ℤ) (w' : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ {ψ : G → G → ℂˣ} (X : ProjectiveRep ψ) (γ : G)
        (v : (CombIndex g → ℤ) → Fin (j+1) → X.V)
        (q : List (BandedFamily (CombIndex g) (Fin (j+1)) × Module.End ℂ X.V)) (s : ℂ),
        q.map Prod.fst = u.map Prod.fst → (q.map Prod.snd).prod = s • X.ρ γ →
        (∀ p ∈ q, IsOfFinOrder (LinearMap.det p.2)) →
        IsScaledTrace t k r A (q.map Prod.snd).prod (handleMultiplicity (r-2) g 0) →
        finrank ℂ X.V ≤ handleMultiplicity (r-2) g j →
        LinearIndependent ℂ (fun x : combPoints g j r w' × Fin (j+1) => v x.1 x.2) →
        (∀ p ∈ q, ∀ σ ∈ combPoints g j r w', p.1.ActsAt v p.2 A σ) →
        ¬ IsOfFinOrder (X.conjugation X γ) := by
  obtain ⟨c,hc,hlevel⟩ := eventually_lattice_level.{0} hg hj w'
  have hn : 1 < (j : ℝ) + 1 := by exact lt_add_of_pos_left _ (by positivity)
  obtain ⟨ε,hε,M,he⟩ := ProjectiveRep.eventually_infinite_order_of_banded_word (G := G)
    h h₀ h₁ hn hc k 1 (u.map Prod.fst) 0 (by
      rw [add_sub_cancel_right]
      exact rank_density_of_periodic_kernel hg hj e u Λ w b hi hu hΛ P k)
  filter_upwards [he,hlevel ε hε M] with r hr hl
  intro A ha ψ X γ v q s hq hs hd ht hdim hli hact
  exact hr A ha X γ _ v _ q s hq hs hd ht (hl v hdim hli)
    (fun p hp σ hσ => hact p hp σ (hσ σ fun _ => by simp))

end CatLib.SlTwo.Comb
