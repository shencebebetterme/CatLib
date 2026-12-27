/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.VonNeumann.BasicConstructionOnSpace
public import CatLib.OperatorAlgebra.VonNeumann.JonesTowerBasis
public import CatLib.OperatorAlgebra.VonNeumann.JonesTowerOnSpace
public import CatLib.OperatorAlgebra.VonNeumann.TraceStarEquiv

@[expose] public section
/-!
# The next level of a Jones tower on one Hilbert space is a factor of type II₁

Let von Neumann algebras `L 0 ⊆ L 1 ⊆ ⋯` on one Hilbert space `H`, with projections `e k` and a
functional `tr`, have the algebraic properties of the iterated basic construction
(`CatLib.Subfactor.IsAlgebraicJonesTower`). Nothing is assumed on the way `tr` or the higher levels sit
on `H`: `tr` is a linear functional, and `L (k + 2)` is a von Neumann algebra that is, as a set,
the span of the products `x * e (k + 1) * y` with `x`, `y` in `L (k + 1)`.

* `CatLib.Subfactor.IsConditionalExpectation.isTrace`: on a factor with a trace, every faithful tracial
  state is that trace; no continuity is assumed.
* `CatLib.Subfactor.IsPimsnerPopaBasis.isTrace`: the functional of a Pimsner–Popa basis is a trace.
* `CatLib.Subfactor.IsAlgebraicJonesTower.isIIOneFactor_add_two`: if `L k ⊆ L (k + 1)` are factors of
  type II₁ and `L (k + 1)` has a finite Pimsner–Popa basis over `L k` for a conditional
  expectation that preserves `tr`, then `L (k + 2)` is a factor of type II₁, with the trace
  `z ↦ r⁻¹ * ∑ i, ∑ m, ⟪b i (ζ m), z (b i (ζ m))⟫` of `CatLib.Subfactor.OnSpace.isTrace`, and
  `[L (k + 2) : L (k + 1)] = [L (k + 1) : L k] < ∞`.
* `CatLib.Subfactor.IsAlgebraicJonesTower.isPimsnerPopaBasis_mul_smul_e`: a Pimsner–Popa basis `b` of
  `L (k + 1)` over `L k` gives the Pimsner–Popa basis `b j * (c • e (k + 1))` of `L (k + 2)` over
  `L (k + 1)`, for `c * c * tr (e 1) = 1`.
-/

open scoped ComplexOrder

namespace CatLib.Subfactor

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a factor with a normal trace, any faithful tracial state preserved
by the expectation must be normal. -/
theorem IsConditionalExpectation.isTrace {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    {E : (H →L[ℂ] H) → H →L[ℂ] H} (h : IsConditionalExpectation N M τ E)
    {σ : (H →L[ℂ] H) → ℂ} (hM : M.IsFactor) (ht : M.IsTrace σ) : M.IsTrace τ := by
  obtain ⟨f, hf, he⟩ := h.faithful
  have hp : ∀ x, 0 ≤ f (star x * x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hf.2.2.2 x hx).le
  refine ht.of_forall_eq fun x hx => ?_
  have heq := ht.eq_smul_of_star_mul_self_nonneg hM f hf.2.1 hp ⟨x, hx⟩
  rw [hf.1, one_mul] at heq
  exact (he ⟨x, hx⟩).symm.trans heq

/-- The functional of a Pimsner–Popa basis of `M` over `N` is a trace of `M`. -/
theorem IsPimsnerPopaBasis.isTrace {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    {E : (H →L[ℂ] H) → H →L[ℂ] H} {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M τ E b) : M.IsTrace τ := by
  obtain ⟨τ₀, hτ₀⟩ := hb.isIIOneFactor_right.2.2
  exact hb.isConditionalExpectation.isTrace hb.isIIOneFactor_right.1 hτ₀

namespace IsAlgebraicJonesTower

variable {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- **The next level of a Jones tower is a factor of type II₁ of the same index.** Let von
Neumann algebras `L 0 ⊆ L 1 ⊆ ⋯` on one Hilbert space have the algebraic properties of the
iterated basic construction, for projections `e` and a functional `tr`. If `L k` and `L (k + 1)`
are factors of type II₁ and `L (k + 1)` has a finite Pimsner–Popa basis `b` over `L k` for a
conditional expectation `EN` that preserves `tr`, then `L (k + 2)` is a factor of type II₁, and
the Jones index of `L (k + 1)` in `L (k + 2)` is the index of `L k` in `L (k + 1)`, which is
finite. -/
theorem isIIOneFactor_add_two
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr) (k : ℕ)
    (hN : (L k).IsIIOneFactor) (hM : (L (k + 1)).IsIIOneFactor)
    {EN : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hEN : IsConditionalExpectation (L k) (L (k + 1)) (fun x => tr x) EN)
    (hb : IsQuasiBasis (L (k + 1)) EN b) :
    (L (k + 2)).IsIIOneFactor ∧
      jonesIndex (L (k + 1)) (L (k + 2)) = jonesIndex (L k) (L (k + 1)) ∧
      jonesIndex (L k) (L (k + 1)) ≠ ⊤ := by
  obtain ⟨τ₀, hτ₀⟩ := hM.2.2
  have hτ : (L (k + 1)).IsTrace (fun x => tr x) := hEN.isTrace hM.1 hτ₀
  have hNM : L k ≤ L (k + 1) := h.mono k
  have hMP : L (k + 1) ≤ L (k + 2) := h.mono (k + 1)
  have hE : IsExpectation (L k) (L (k + 1)) EN := hEN.isExpectation
  have hEτ : ∀ x ∈ L (k + 1), tr (EN x) = tr x := fun x hx => hEN.map_eq hx
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  -- the basis, indexed by an initial segment of the natural numbers
  have hbn := hb.reindex (Fintype.equivFin ι).symm
  set b' : Fin (Fintype.card ι) → H →L[ℂ] H := b ∘ (Fintype.equivFin ι).symm with hb'
  obtain ⟨r, hr⟩ := hbn.exists_sum_eq_smul_one hM.1 hE
  have hr' : ∑ i, b' i * star (b' i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le one_pos (hbn.one_le hE hr')
  -- the Jones projection
  have he : IsStarProjection (e (k + 1)) := h.e_isStarProjection k
  have heN' : ∀ a ∈ L k, e (k + 1) * a = a * e (k + 1) := fun a ha => h.e_commute k ha
  have heN : e (k + 1) ∈ (L k).commutant :=
    mem_commutant_iff.2 fun a ha => (heN' a ha).symm
  have hEtr : ∀ x ∈ (L (k + 1)).toStarSubalgebra, ∀ z ∈ (L k).toStarSubalgebra,
      tr (EN x * z) = tr (x * z) :=
    fun x hx z hz => tr_map_mul_of_isConditionalExpectation hEN hx hz
  have hexe : ∀ x ∈ L (k + 1), e (k + 1) * x * e (k + 1) = EN x * e (k + 1) := fun x hx =>
    h.e_mul_mul_e_eq k hx (hE.map_mem hx) (hEtr x hx)
  have hsum : ∑ i, b' i * e (k + 1) * star (b' i) = 1 :=
    h.sum_mul_e_mul_star_eq_one k hbn.1 (fun x hx => hE.map_mem hx) hEtr hbn.2
  have heP : e (k + 1) ∈ L (k + 2) := h.e_mem k
  have hPle : ∀ z ∈ L (k + 2), z ∈ Submodule.span ℂ
      {z : H →L[ℂ] H | ∃ x ∈ L (k + 1), ∃ y ∈ L (k + 1), z = x * e (k + 1) * y} := by
    intro z hz
    have h1 := h.span_eq k
    exact h1 ▸ hz
  -- factor, trace, dimension and index of the next level
  have hPfac : (L (k + 2)).IsFactor :=
    OnSpace.isFactor hN.1 (hτ.of_le hNM) hE hbn he heN' hexe hsum hMP heP hPle
  obtain ⟨K, ζ, hζe, hζ⟩ :=
    (hτ.of_le hNM).exists_vectors_sum_inner_apply_eq hN heN he (h.e_ne_zero k)
  obtain ⟨σ, hσ, -, -, hmarkov⟩ := OnSpace.exists_isTrace hτ hE hEτ hbn hr' hr0 he heN' hexe
    hsum hMP hPle hζe hζ
  have hPinf : ¬ FiniteDimensional ℂ (L (k + 2)).toStarSubalgebra := fun hfin =>
    hM.2.1 (FiniteDimensional.of_injective (StarSubalgebra.inclusion hMP).toAlgHom.toLinearMap
      (StarSubalgebra.inclusion_injective hMP))
  have hidx : jonesIndex (L k) (L (k + 1)) = ENNReal.ofReal r :=
    jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE hτ hEτ hbn hr'
  refine ⟨⟨hPfac, hPinf, σ, hσ⟩, ?_, ?_⟩
  · rw [jonesIndex_eq_of_markov hM.1 hMP hE hbn he heN heP hexe hsum hPle hσ hr0 hmarkov, hidx]
  · rw [hidx]
    exact ENNReal.ofReal_ne_top

/-- **The Pimsner–Popa basis of the next level.** In a Jones tower of von Neumann algebras on one
Hilbert space let `b` be a Pimsner–Popa basis of `L (k + 1)` over `L k` for a conditional
expectation that preserves the trace of the tower, let `c` be a real scalar with
`c * c * tr (e 1) = 1`, and let `F` be a conditional expectation of `L (k + 2)` onto `L (k + 1)`
that preserves the trace. Then `L (k + 2)` is a factor of type II₁ of finite index over
`L (k + 1)`, the family `b j * (c • e (k + 1))` is a Pimsner–Popa basis of `L (k + 2)` over
`L (k + 1)` for `F`, and `∑ j, (b j * (c • e (k + 1))) * star (b j * (c • e (k + 1)))` is the
scalar `c * c`. -/
theorem isPimsnerPopaBasis_mul_smul_e
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr) (k : ℕ)
    {EN : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis (L k) (L (k + 1)) (fun x => tr x) EN b) {c : ℂ}
    (hcs : star c = c) (hc : c * c * tr (e 1) = 1) {F : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hF : IsConditionalExpectation (L (k + 1)) (L (k + 2)) (fun x => tr x) F) :
    IsPimsnerPopaBasis (L (k + 1)) (L (k + 2)) (fun x => tr x) F
        (fun j => b j * (c • e (k + 1))) ∧
      ∑ j, b j * (c • e (k + 1)) * star (b j * (c • e (k + 1))) =
        (c * c) • (1 : H →L[ℂ] H) := by
  obtain ⟨hq, hsum⟩ := h.isQuasiBasis_mul_smul_e k hb.isConditionalExpectation hb.isQuasiBasis
    hcs hc hF
  obtain ⟨hP, hidx, hfin⟩ := h.isIIOneFactor_add_two k hb.isIIOneFactor_left
    hb.isIIOneFactor_right hb.isConditionalExpectation hb.isQuasiBasis
  exact ⟨hq.isPimsnerPopaBasis hb.isIIOneFactor_right hP (hidx ▸ hfin) hF, hsum⟩

end IsAlgebraicJonesTower

end CatLib.Subfactor
