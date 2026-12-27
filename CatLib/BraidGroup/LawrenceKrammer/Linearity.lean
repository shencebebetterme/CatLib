/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, LawrenceKrammer/Parameters, LawrenceKrammer/Proofs.
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.FinCases
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import CatLib.BraidGroup.LawrenceKrammer.Faithful

@[expose] public section

/-!
# Parameter rings for the Lawrence–Krammer representation

The Lawrence–Krammer representation is faithful when its two parameters satisfy no polynomial
relation with integer coefficients (`LawrenceKrammer.rep_injective_of_eval₂Hom_injective`). This
file provides that independence, as injectivity of the evaluation of integer polynomials in two
variables, in two of the three cases of the theorem of Bigelow and Krammer, and the parameters
of the third:

* `eval₂Hom_single_injective`: the two monomials `q`, `t` of the ring of Laurent polynomials
  `ℤ[q^{±1}, t^{±1}]`, taken as the group ring of `ℤ × ℤ` over `ℤ`;
* `eval₂Hom_algebraMap_X_injective`: the two variables in a ring containing the polynomial ring
  in two variables over `ℝ`, such as its field of fractions;
* `exists_algebraicIndependent_real`: there are two invertible real numbers that are
  algebraically independent over `ℚ`, and so over `ℤ`.

It also counts the pairs `(j, k)` with `j < k < n` that index the basis of the representation
(`card_pair`).
-/

namespace CatLib.LawrenceKrammer

/-- The number of pairs `(j, k)` with `j < k < n` is `n (n - 1) / 2`. -/
theorem card_pair (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  have h : ∀ k : Fin n, (∑ j : Fin n, if j < k then 1 else 0) = (k : ℕ) := by
    intro k
    rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

/-- The additive map `(Fin 2 →₀ ℕ) → ℤ × ℤ` that sends an exponent vector to its two entries. -/
noncomputable def expHom : (Fin 2 →₀ ℕ) →+ ℤ × ℤ :=
  AddMonoidHom.prod ((Nat.castAddMonoidHom ℤ).comp (Finsupp.applyAddHom 0))
    ((Nat.castAddMonoidHom ℤ).comp (Finsupp.applyAddHom 1))

/-- An exponent vector is determined by its two entries: `expHom` is injective. -/
theorem expHom_injective : Function.Injective expHom := by
  intro a b h
  have h0 : (a 0 : ℤ) = b 0 := congrArg Prod.fst h
  have h1 : (a 1 : ℤ) = b 1 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1

/-- The two monomials `q`, `t` of the ring of Laurent polynomials `ℤ[q^{±1}, t^{±1}]`, the group
ring of `ℤ × ℤ`, satisfy no polynomial relation with integer coefficients. -/
theorem eval₂Hom_single_injective :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom (AddMonoidAlgebra ℤ (ℤ × ℤ)))
      ![AddMonoidAlgebra.single (1, 0) 1, AddMonoidAlgebra.single (0, 1) 1]) := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom (AddMonoidAlgebra ℤ (ℤ × ℤ)))
      ![AddMonoidAlgebra.single (1, 0) 1, AddMonoidAlgebra.single (0, 1) 1] =
      AddMonoidAlgebra.mapDomainRingHom ℤ expHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      simp [MvPolynomial.C, MvPolynomial.monomial]
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      fin_cases i
      · simp [MvPolynomial.X, MvPolynomial.monomial, expHom]
      · simp [MvPolynomial.X, MvPolynomial.monomial, expHom]
  rw [h]
  exact AddMonoidAlgebra.mapDomain_injective expHom_injective

/-- In a commutative ring containing the polynomial ring in two variables over `ℝ`, for instance
in the field of rational functions in two variables over `ℝ`, the two variables satisfy no
polynomial relation with integer coefficients. -/
theorem eval₂Hom_algebraMap_X_injective {K : Type*} [CommRing K]
    [Algebra (MvPolynomial (Fin 2) ℝ) K]
    (hK : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℝ) K)) :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom K)
      ![algebraMap (MvPolynomial (Fin 2) ℝ) K (MvPolynomial.X 0),
        algebraMap (MvPolynomial (Fin 2) ℝ) K (MvPolynomial.X 1)]) := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom K)
      ![algebraMap (MvPolynomial (Fin 2) ℝ) K (MvPolynomial.X 0),
        algebraMap (MvPolynomial (Fin 2) ℝ) K (MvPolynomial.X 1)] =
      (algebraMap (MvPolynomial (Fin 2) ℝ) K).comp (MvPolynomial.map (Int.castRingHom ℝ)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      fin_cases i <;> simp
  rw [h]
  exact hK.comp (MvPolynomial.map_injective _ Int.cast_injective)

/-- There are two invertible real numbers that are algebraically independent over the rationals:
a transcendence basis of the reals over the rationals is uncountable, as the reals are, and any
two of its members will do. -/
theorem exists_algebraicIndependent_real :
    ∃ q t : ℝˣ, AlgebraicIndependent ℚ ![(q : ℝ), (t : ℝ)] := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hne : Nonempty s := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have halg : Algebra.IsAlgebraic ℚ ℝ := hs.isEmpty_iff_isAlgebraic.1 hempty
    have h1 : Cardinal.mk ℝ ≤ max (Cardinal.mk ℚ) Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
    rw [Cardinal.mk_real, Cardinal.mkRat, max_self] at h1
    exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 h1)
  have hcard := hs.lift_cardinalMk_eq_max_lift
  simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mkRat] at hcard
  have hlt : Cardinal.aleph0 < Cardinal.mk s := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : Cardinal.continuum ≤ Cardinal.aleph0 := by
      rw [hcard]
      exact sup_le (sup_le le_rfl hle) le_rfl
    exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 h1)
  have hnt : Nontrivial s := Cardinal.one_lt_iff_nontrivial.1 (Cardinal.one_lt_aleph0.trans hlt)
  obtain ⟨a, b, hab⟩ := exists_pair_ne s
  have hinj : Function.Injective (![a, b] : Fin 2 → s) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hab | exact absurd h.symm hab
  have h2 := hs.1.comp _ hinj
  have e : (Subtype.val ∘ ![a, b] : Fin 2 → ℝ) = ![(a : ℝ), (b : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h2
  exact ⟨Units.mk0 (a : ℝ) (h2.ne_zero 0), Units.mk0 (b : ℝ) (h2.ne_zero 1), h2⟩

end CatLib.LawrenceKrammer

/-!
# Braid groups are linear: proof

The Lawrence–Krammer representation in matrix form is faithful whenever its two parameters
satisfy no polynomial relation with integer coefficients, that is, whenever they are
algebraically independent over `ℤ` (`LawrenceKrammer.rep_injective_of_eval₂Hom_injective` and
`LawrenceKrammer.rep_injective`, proved in `CatLib.BraidGroup.LawrenceKrammer.Faithful` by Krammer's
method of positive braids). This file specialises that statement to the rings of the theorem and
derives linearity.
-/

namespace CatLib.LawrenceKrammer

/-- A faithful Lawrence–Krammer representation over a field gives an embedding of the braid
group in a group of invertible matrices of size `n (n - 1) / 2`, and an isomorphism of the braid
group with a subgroup of it. -/
theorem exists_injective_hom_of_rep_injective {K : Type} [Field K] (q t : Kˣ) (n : ℕ)
    (h : Function.Injective (rep q t n)) :
    ∃ f : CatLib.ArtinBraid.GroupOn n →* GL (Fin (n * (n - 1) / 2)) K,
      Function.Injective f ∧
      (∃ H : Subgroup (GL (Fin (n * (n - 1) / 2)) K), Nonempty (CatLib.ArtinBraid.GroupOn n ≃* H)) ∧
      ∃ (q t : Kˣ) (e : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin (n * (n - 1) / 2)),
        ∀ b : CatLib.ArtinBraid.GroupOn n,
          (f b : Matrix (Fin (n * (n - 1) / 2)) (Fin (n * (n - 1) / 2)) K) =
            Matrix.reindex e e (rep q t n b : Matrix _ _ K) := by
  have hφ : Function.Injective (Units.mapEquiv (Matrix.reindexAlgEquiv K K
      (Fintype.equivFinOfCardEq (card_pair n))).toMulEquiv) := MulEquiv.injective _
  have hf : Function.Injective ((Units.mapEquiv (Matrix.reindexAlgEquiv K K
      (Fintype.equivFinOfCardEq (card_pair n))).toMulEquiv).toMonoidHom.comp (rep q t n)) :=
    hφ.comp h
  exact ⟨_, hf, ⟨_, ⟨MonoidHom.ofInjective hf⟩⟩, q, t, Fintype.equivFinOfCardEq (card_pair n),
    fun b => rfl⟩

attribute [local instance 100000] IsStrictOrderedRing.toCharZero

/-- **Braid groups are linear** (Bigelow, Krammer).

Route: the published proof (Bigelow, Section 3.3) is topological and concerns the representation on
H_2 of a covering of the space of pairs of points of the punctured disc; it cites Lemma 2.1 (the
Basic Lemma: the pairing of noodles with forks is well defined and unchanged by braids in the
kernel), Lemma 3.1 (the Key Lemma: the pairing vanishes exactly when the tine of the fork can be
isotoped off the noodle), Lemma 3.6 (digons) and the action of the full twist by q^{2n} t^2.
Departure: this proof is about the matrix form of Theorem 4.1 on the braid group given by Artin's
presentation and uses none of these; it is algebraic, after Krammer (Braid groups are linear, Ann.
of Math. 155, 2002): every braid is a quotient of positive braids
(`CatLib.ArtinBraid.exists_garside_pow_mul_mem`); in suitable coordinates the matrices at t = 0 have
non-negative entries whose vanishing rows detect the generators that divide a positive braid on the
left (`LawrenceKrammer.exists_wordBraid_eq_σ_mul`); hence positive braids with equal matrices over
ℤ[q, t] are equal (`LawrenceKrammer.wordBraid_eq_of_wordMatrix_X_eq`), which gives
`LawrenceKrammer.rep_injective_of_eval₂Hom_injective` and, for parameters that are algebraically
independent over ℤ, `LawrenceKrammer.rep_injective`; the ring of Laurent polynomials and the field
of rational functions are covered by `LawrenceKrammer.eval₂Hom_single_injective` and
`LawrenceKrammer.eval₂Hom_algebraMap_X_injective`, and the real parameters, which
`LawrenceKrammer.exists_algebraicIndependent_real` provides, by restricting their algebraic
independence from ℚ to ℤ. -/
theorem braidGroup_linear (n : ℕ) :
    (∃ (K : Type) (_ : Field K) (f : CatLib.ArtinBraid.GroupOn n →* GL (Fin (n * (n - 1) / 2)) K),
        Function.Injective f ∧
        (∃ H : Subgroup (GL (Fin (n * (n - 1) / 2)) K), Nonempty (CatLib.ArtinBraid.GroupOn n ≃* H)) ∧
        ∃ (q t : Kˣ) (e : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin (n * (n - 1) / 2)),
          ∀ b : CatLib.ArtinBraid.GroupOn n,
            (f b : Matrix (Fin (n * (n - 1) / 2)) (Fin (n * (n - 1) / 2)) K) =
              Matrix.reindex e e (rep q t n b : Matrix _ _ K)) ∧
    (∃ q t : (AddMonoidAlgebra ℤ (ℤ × ℤ))ˣ,
        (q : AddMonoidAlgebra ℤ (ℤ × ℤ)) = AddMonoidAlgebra.single (1, 0) 1 ∧
        (t : AddMonoidAlgebra ℤ (ℤ × ℤ)) = AddMonoidAlgebra.single (0, 1) 1 ∧
        Function.Injective (rep q t n)) ∧
    (∃ q t : (FractionRing (MvPolynomial (Fin 2) ℝ))ˣ,
        (q : FractionRing (MvPolynomial (Fin 2) ℝ)) =
          algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
            (MvPolynomial.X 0) ∧
        (t : FractionRing (MvPolynomial (Fin 2) ℝ)) =
          algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
            (MvPolynomial.X 1) ∧
        Function.Injective (rep q t n)) ∧
    (∃ q t : ℝˣ, AlgebraicIndependent ℚ ![(q : ℝ), (t : ℝ)]) ∧
    ∀ q t : ℝˣ, AlgebraicIndependent ℚ ![(q : ℝ), (t : ℝ)] → Function.Injective (rep q t n) := by
  -- the two variables as units of the field of rational functions
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℝ)
      (FractionRing (MvPolynomial (Fin 2) ℝ))) := IsFractionRing.injective _ _
  have h0 : algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
      (MvPolynomial.X 0) ≠ 0 := fun h0 =>
    MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 2) (hinj (h0.trans (map_zero _).symm))
  have h1 : algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
      (MvPolynomial.X 1) ≠ 0 := fun h1 =>
    MvPolynomial.X_ne_zero (R := ℝ) (1 : Fin 2) (hinj (h1.trans (map_zero _).symm))
  have hK : Function.Injective (rep (Units.mk0 _ h0) (Units.mk0 _ h1) n) := by
    apply rep_injective_of_eval₂Hom_injective
    rw [Units.val_mk0, Units.val_mk0]
    exact eval₂Hom_algebraMap_X_injective hinj
  -- the two monomials as units of the ring of Laurent polynomials
  have hq : (AddMonoidAlgebra.single (1, 0) 1 : AddMonoidAlgebra ℤ (ℤ × ℤ)) *
      AddMonoidAlgebra.single (-1, 0) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    rfl
  have ht : (AddMonoidAlgebra.single (0, 1) 1 : AddMonoidAlgebra ℤ (ℤ × ℤ)) *
      AddMonoidAlgebra.single (0, -1) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    rfl
  have hΛ : Function.Injective
      (rep (Units.mkOfMulEqOne _ _ hq) (Units.mkOfMulEqOne _ _ ht) n) := by
    apply rep_injective_of_eval₂Hom_injective
    rw [Units.val_mkOfMulEqOne, Units.val_mkOfMulEqOne]
    exact eval₂Hom_single_injective
  refine ⟨⟨FractionRing (MvPolynomial (Fin 2) ℝ), inferInstance,
    exists_injective_hom_of_rep_injective _ _ n hK⟩, ?_, ?_, exists_algebraicIndependent_real, ?_⟩
  · exact ⟨_, _, Units.val_mkOfMulEqOne hq, Units.val_mkOfMulEqOne ht, hΛ⟩
  · exact ⟨_, _, Units.val_mk0 h0, Units.val_mk0 h1, hK⟩
  · intro q t h
    exact rep_injective q t (h.restrictScalars (algebraMap ℤ ℚ).injective_int) n

end CatLib.LawrenceKrammer
