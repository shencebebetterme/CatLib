/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:02:19 +08:00
-/
module

public import CatLib.NumberTheory.CyclicExpansion.Banded
public import CatLib.RepresentationTheory.Projective.InvariantBlock

/-! # Infinite projective image from cyclic trace expansions
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep
open scoped LaurentPolynomial
open Module Filter CyclicExpansion

variable {K G : Type*} [Field K] [Group G]

/-- A torsion determinant makes periodicity of the lift equivalent to
periodicity of its projective class. -/
theorem isOfFinOrder_conjugation_iff {ψ : G → G → Kˣ} (X : ProjectiveRep ψ) (g : G)
    (hd : IsOfFinOrder (LinearMap.det (X.ρ g))) :
    IsOfFinOrder (X.conjugation X g) ↔ IsOfFinOrder (X.ρ g) := by
  constructor
  · intro h
    obtain ⟨m,hm,he⟩ := h.exists_pow_eq_one
    obtain ⟨_,hs⟩ := (X.conjugation_pow_eq_one_iff g m).mp he
    exact LinearMap.isOfFinOrder_of_scalar_power_det hd hm hs
  · intro h
    obtain ⟨m,hm,he⟩ := h.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m,hm,(X.conjugation_pow_eq_one_iff g m).mpr ⟨1,by rw [one_smul,he]⟩⟩

variable {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]}

/-- An asymptotic test for infinite projective order. The polynomial in
the rank test uses only the Laurent support and a fixed positive integer. -/
theorem exists_infinite_order_test (h : IsCyclicExpansion t P) (h₀ : P ≠ 0) (h₁ : ¬ IsUnit P)
    {b : ℝ} (hb : b < 2) (B : ℝ) (k : ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ {ψ : G → G → ℂˣ} (X : ProjectiveRep ψ) (g : G) (D : ℝ), 0 < D →
        (finrank ℂ X.V : ℝ) ≤ B * D → IsScaledTrace t k r A (X.ρ g) D →
        IsOfFinOrder (LinearMap.det (X.ρ g)) →
        (finrank ℂ X.V : ℝ) < (finrank ℂ (LinearMap.range (Polynomial.aeval
          (X.ρ g) (supportPolynomial P A k N))) : ℝ) + b * D →
        ¬ IsOfFinOrder (X.conjugation X g) := by
  obtain ⟨N,hN,he⟩ := exists_rank_gap h h₀ h₁ hb B k
  refine ⟨N,hN,?_⟩
  filter_upwards [he] with r hr
  intro A ha ψ X g D hD hB ht hd hh hu
  exact hh.not_ge (hr A ha (X.ρ g) D hD hB ht ((X.isOfFinOrder_conjugation_iff g hd).mp hu))

/-- If the reference dimension exceeds half the space dimension, traces
alone suffice to prove infinitude of the projective image. -/
theorem eventually_infinite_image (h : IsCyclicExpansion t P) (h₀ : P ≠ 0) (h₁ : ¬ IsUnit P)
    {B : ℝ} (hB : B < 2) (k : ℤ) :
    ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ {ψ : G → G → ℂˣ} (X : ProjectiveRep ψ) (g : G) (D : ℝ), 0 < D →
        (finrank ℂ X.V : ℝ) ≤ B * D → IsScaledTrace t k r A (X.ρ g) D →
        IsOfFinOrder (LinearMap.det (X.ρ g)) →
        (Set.range (X.conjugation X)).Infinite := by
  filter_upwards [eventually_infinite_of_dimension h h₀ h₁ hB k] with r hr
  intro A ha ψ X g D hD hd ht hg
  apply X.infinite_image_of_infinite_order g
  rw [X.isOfFinOrder_conjugation_iff g hg]
  exact hr A ha _ _ hD hd ht

open BandedFamily

/-- If the determinants of the letters are torsion, a periodic projective
class gives a genuinely periodic product. Any lift can be used. -/
theorem isOfFinOrder_word_of_conjugation {ψ : G → G → Kˣ} (X : ProjectiveRep ψ) (g : G)
    (w : List (Module.End K X.V)) {s : K} (hw : w.prod = s • X.ρ g)
    (hd : ∀ p ∈ w, IsOfFinOrder (LinearMap.det p))
    (hg : IsOfFinOrder (X.conjugation X g)) : IsOfFinOrder w.prod := by
  have hprod : IsOfFinOrder (LinearMap.det w.prod) := by
    clear hw
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.prod_cons,map_mul]
      exact (hd a List.mem_cons_self).mul (ih fun p hp => hd p (List.mem_cons_of_mem _ hp))
  obtain ⟨m,hm,he⟩ := hg.exists_pow_eq_one
  obtain ⟨c,hs⟩ := (X.conjugation_pow_eq_one_iff g m).mp he
  exact LinearMap.isOfFinOrder_of_scalar_power_det hprod hm
    (c := s ^ m * c) (by rw [hw,smul_pow,hs,smul_smul])

/-- A word with a nonzero nonunit cyclic trace polynomial has infinite
projective order at all high levels if its binomial products have generic
rank density at least `n - 1`. Only the action of single letters on the
lattice vectors and their torsion determinants are needed at each level. -/
theorem eventually_infinite_order_of_banded_word {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : IsCyclicExpansion t P) (h₀ : P ≠ 0) (h₁ : ¬ IsUnit P)
    {n c : ℝ} (hn : 1 < n) (hc : 0 < c) (k : ℤ) (B : ℕ) (w : List (BandedFamily ι κ)) (m : ℕ)
    (hT : ∀ N > 0, ((wordFamily w).binomialFamily N (shiftedSupport P k)).HasRankDensity (n-1)) :
    ∃ ε > 0, ∃ M, ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ {ψ : G → G → ℂˣ} (X : ProjectiveRep ψ) (g : G) (D : ℝ)
        (e : (ι → ℤ) → κ → X.V) (R : Finset (ι → ℤ))
        (u : List (BandedFamily ι κ × Module.End ℂ X.V)) (s : ℂ),
        u.map Prod.fst = w → (u.map Prod.snd).prod = s • X.ρ g →
        (∀ p ∈ u, IsOfFinOrder (LinearMap.det p.2)) →
        IsScaledTrace t k r A (u.map Prod.snd).prod D →
        IsLatticeLevel e R r B M D n c ε →
        (∀ p ∈ u, ∀ σ ∈ boxInterior R m, p.1.ActsAt e p.2 A σ) →
        ¬ IsOfFinOrder (X.conjugation X g) := by
  obtain ⟨ε,hε,M,he⟩ := eventually_infinite_of_banded h h₀ h₁ hn hc k B
    (wordFamily w) (m + wordRadius w) hT
  refine ⟨ε,hε,M,?_⟩
  filter_upwards [he] with r hr
  intro A ha ψ X g D e R u s hw hs hd ht hl hact hg
  refine hr A ha _ D e R ht hl ?_ (X.isOfFinOrder_word_of_conjugation g _ hs ?_ hg)
  · intro σ hσ
    rw [← hw]
    apply ActsAt.wordFamily A.ne_zero u
    intro p hp τ hτ
    apply hact p hp
    intro υ hυ
    apply hσ
    intro i
    rw [Nat.cast_add,← hw]
    exact (abs_sub_le _ (τ i) _).trans (add_le_add (hυ i) (hτ i))
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hd q hq

end CatLib.ProjectiveRep
