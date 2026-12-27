/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, GroupTheory/MagnusLie, RingTheory/FreeSeriesCoeff, GroupTheory/MagnusOrder.
-/
module

public import CatLib.GroupTheory.FreeGroup.Magnus
public import CatLib.RingTheory.FreeAlgebraWords
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Preorder.Finite

@[expose] public section

open GradedCompletion

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The term of degree `m + n` of a product of a series that starts in degree `m` and one that
starts in degree `n` is the product of their terms of degrees `m` and `n`. -/
theorem component_add_mul_of_mem_degreeGE {m n : ℕ} {x y : GradedCompletion 𝒜}
    (hx : x ∈ degreeGE 𝒜 m) (hy : y ∈ degreeGE 𝒜 n) :
    component 𝒜 (m + n) (x * y) = component 𝒜 m x * component 𝒜 n y := by
  rw [mem_degreeGE] at hx hy
  rw [component_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨p, q⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h : p < m
    · rw [hx _ h, zero_mul]
    · have hq : q < n := by
        by_contra hq
        exact hne (Prod.ext (by dsimp only at hp ⊢; omega) (by dsimp only at hp ⊢; omega))
      rw [hy _ hq, mul_zero]
  · intro h
    exact absurd
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : (m, n).1 + (m, n).2 = m + n)) h

/-- If `x` and `y` are `1` plus terms of degree at least `n`, so is `x * y`. -/
theorem sub_one_mul_mem_degreeGE {n : ℕ} {x y : GradedCompletion 𝒜}
    (hx : x - 1 ∈ degreeGE 𝒜 n) (hy : y - 1 ∈ degreeGE 𝒜 n) : x * y - 1 ∈ degreeGE 𝒜 n := by
  have e : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ hx hy)
    (degreeGE_antitone 𝒜 (Nat.le_add_right n n) (mul_mem_degreeGE hx hy))

/-- If `x` and `y` are `1` plus terms of degree at least `n`, with `n` positive, the term of
degree `n` of `x * y` is the sum of those of `x` and `y`. -/
theorem component_mul_of_sub_one_mem_degreeGE {n : ℕ} (hn : 0 < n) {x y : GradedCompletion 𝒜}
    (hx : x - 1 ∈ degreeGE 𝒜 n) (hy : y - 1 ∈ degreeGE 𝒜 n) :
    component 𝒜 n (x * y - 1) = component 𝒜 n (x - 1) + component 𝒜 n (y - 1) := by
  have e : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one]; abel
  rw [e, map_add, map_add, mem_degreeGE.mp (mul_mem_degreeGE hx hy) n (by omega), add_zero]

end GradedCompletion

/-!
# Word coefficients of power series in non-commuting variables

The completed free algebra `GradedCompletion (FreeAlgebra.gradedPart R X)` consists of the formal
power series in the non-commuting variables `X`. Such a series is determined by its coefficients
on the words in the letters `X`.
-/

open GradedCompletion

namespace FreeAlgebra

variable (R : Type*) [CommRing R] {X : Type*}

/-- The coefficient of the word `w` in a power series in non-commuting variables, as a linear
functional on the series: the coordinate on `w` of the term whose degree is the length of `w`,
in the basis of the free algebra formed by the words. -/
noncomputable def wordCoeffL (w : FreeMonoid X) :
    GradedCompletion (gradedPart R X) →ₗ[R] R :=
  (Finsupp.lapply w ∘ₗ ((basisFreeMonoid R X).repr : FreeAlgebra R X →ₗ[R] FreeMonoid X →₀ R)) ∘ₗ
    component (gradedPart R X) w.length

/-- The coefficient of the word `w` in a series is the coordinate on `w` of the term whose degree is
the length of `w`. -/
theorem wordCoeffL_apply (w : FreeMonoid X) (x : GradedCompletion (gradedPart R X)) :
    wordCoeffL R w x = (basisFreeMonoid R X).repr (component (gradedPart R X) w.length x) w :=
  rfl

/-- The linear functional `wordCoeffL` is the coefficient function `wordCoeff`. -/
theorem wordCoeffL_eq_wordCoeff (w : FreeMonoid X) (x : GradedCompletion (gradedPart R X)) :
    wordCoeffL R w x = wordCoeff R (FreeMonoid.toList w) x :=
  rfl

variable {R}

/-- The coefficient of a word of length `d` is read off the term of degree `d`. -/
theorem wordCoeffL_apply_of_length {w : FreeMonoid X} {d : ℕ} (h : w.length = d)
    (x : GradedCompletion (gradedPart R X)) :
    wordCoeffL R w x = (basisFreeMonoid R X).repr (component (gradedPart R X) d x) w := by
  subst h
  rfl

/-- In the term of degree `d` of a series only words of length `d` occur. -/
theorem repr_component_eq_zero {w : FreeMonoid X} {d : ℕ} (h : w.length ≠ d)
    (x : GradedCompletion (gradedPart R X)) :
    (basisFreeMonoid R X).repr (component (gradedPart R X) d x) w = 0 :=
  repr_eq_zero_of_mem_gradedPart (component_mem d x) h

/-- The term of degree `d` of a series vanishes exactly when the coefficients of all words of
length `d` vanish. -/
theorem component_eq_zero_iff {d : ℕ} {x : GradedCompletion (gradedPart R X)} :
    component (gradedPart R X) d x = 0 ↔
      ∀ w : FreeMonoid X, w.length = d → wordCoeffL R w x = 0 := by
  constructor
  · intro h w hw
    rw [wordCoeffL_apply_of_length hw, h, map_zero, Finsupp.zero_apply]
  · intro h
    rw [← (basisFreeMonoid R X).repr.map_eq_zero_iff]
    ext w
    rw [Finsupp.zero_apply]
    by_cases hw : w.length = d
    · rw [← wordCoeffL_apply_of_length hw]
      exact h w hw
    · exact repr_component_eq_zero hw x

/-- Two terms of degree `d` agree exactly when the coefficients of all words of length `d`
agree. -/
theorem component_eq_component_iff {d : ℕ} {x y : GradedCompletion (gradedPart R X)} :
    component (gradedPart R X) d x = component (gradedPart R X) d y ↔
      ∀ w : FreeMonoid X, w.length = d → wordCoeffL R w x = wordCoeffL R w y := by
  rw [← sub_eq_zero, ← map_sub, component_eq_zero_iff]
  refine forall₂_congr fun w _ => ?_
  rw [map_sub, sub_eq_zero]

/-- A power series in non-commuting variables is determined by its word coefficients. -/
theorem ext_wordCoeffL {x y : GradedCompletion (gradedPart R X)}
    (h : ∀ w : FreeMonoid X, wordCoeffL R w x = wordCoeffL R w y) : x = y :=
  GradedCompletion.ext fun _ => component_eq_component_iff.mpr fun w _ => h w

/-- A series has no term of degree less than `n` exactly when the coefficients of all words
of length less than `n` vanish. -/
theorem mem_degreeGE_iff {n : ℕ} {x : GradedCompletion (gradedPart R X)} :
    x ∈ degreeGE (gradedPart R X) n ↔
      ∀ w : FreeMonoid X, w.length < n → wordCoeffL R w x = 0 := by
  rw [mem_degreeGE]
  constructor
  · intro h w hw
    exact component_eq_zero_iff.mp (h w.length hw) w rfl
  · intro h d hd
    exact component_eq_zero_iff.mpr fun w hw => h w (hw ▸ hd)

end FreeAlgebra

/-!
# Comparing Magnus expansions at their first differing word

The words in a linearly ordered alphabet are ordered first by length and then lexicographically.
Two series with integer coefficients in non-commuting variables are compared at the first word
on which their coefficients differ.  Pulled back along the Magnus expansion this is a strict
total order on the free group.  It is invariant under multiplication on both sides, and also
under every endomorphism that is the identity on the abelianisation, because multiplication by
a series with constant term `1`, and such an endomorphism, leave the first non-zero term of a
series unchanged.

## Main definitions

* `FreeGroup.WordPrecedes`: the order on words by length and then lexicographically.
* `FreeGroup.SeriesLT`: comparison of two series at the first word where they differ.

## Main results

* `FreeGroup.magnus_seriesLT_trichotomy`, `FreeGroup.magnus_seriesLT_mul_left`,
  `FreeGroup.magnus_seriesLT_mul_right`: the bi-invariant total order on the free group.
* `FreeGroup.magnus_seriesLT_map`: invariance under endomorphisms trivial on the abelianisation.
-/

open GradedCompletion FreeAlgebra

namespace FreeGroup

variable {X : Type*} [LinearOrder X]

/-- The word `u` comes before the word `v` when it is shorter, or of the same length and
lexicographically smaller. -/
def WordPrecedes (u v : List X) : Prop :=
  u.length < v.length ∨ u.length = v.length ∧ u < v

/-- The order on words is irreflexive. -/
theorem WordPrecedes.irrefl (u : List X) : ¬WordPrecedes u u := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl u h

/-- The order on words is transitive. -/
theorem WordPrecedes.trans {u v w : List X} (h : WordPrecedes u v) (h' : WordPrecedes v w) :
    WordPrecedes u w := by
  rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h'.symm ▸ h)
  · exact Or.inl (h.symm ▸ h')
  · exact Or.inr ⟨h.trans h', h2.trans h2'⟩

/-- Two different words are comparable. -/
theorem WordPrecedes.trichotomy (u v : List X) : WordPrecedes u v ∨ u = v ∨ WordPrecedes v u := by
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy u v with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The series `f` is smaller than the series `g` when at the first word, by length and then
lexicographically, where their coefficients differ, the coefficient of `f` is smaller. -/
def SeriesLT (f g : GradedCompletion (gradedPart ℤ X)) : Prop :=
  ∃ v : List X, (∀ w, WordPrecedes w v → wordCoeff ℤ w f = wordCoeff ℤ w g) ∧
    wordCoeff ℤ v f < wordCoeff ℤ v g

/-- No series is smaller than itself. -/
theorem seriesLT_irrefl (f : GradedCompletion (gradedPart ℤ X)) : ¬SeriesLT f f := by
  rintro ⟨v, -, h⟩
  exact lt_irrefl _ h

/-- The comparison of series is transitive. -/
theorem SeriesLT.trans {f g h : GradedCompletion (gradedPart ℤ X)} (h₁ : SeriesLT f g)
    (h₂ : SeriesLT g h) : SeriesLT f h := by
  obtain ⟨v, hv, hlt⟩ := h₁
  obtain ⟨v', hv', hlt'⟩ := h₂
  rcases WordPrecedes.trichotomy v v' with h' | rfl | h'
  · refine ⟨v, fun w hw => (hv w hw).trans (hv' w (hw.trans h')), ?_⟩
    rw [← hv' v h']
    exact hlt
  · exact ⟨v, fun w hw => (hv w hw).trans (hv' w hw), hlt.trans hlt'⟩
  · refine ⟨v', fun w hw => (hv w (hw.trans h')).trans (hv' w hw), ?_⟩
    rw [hv v' h']
    exact hlt'

omit [LinearOrder X] in
/-- The coefficient of a word, as a linear functional. -/
theorem wordCoeff_eq_wordCoeffL (v : List X) (f : GradedCompletion (gradedPart ℤ X)) :
    wordCoeff ℤ v f = wordCoeffL ℤ (FreeMonoid.ofList v) f :=
  (wordCoeffL_eq_wordCoeff ℤ (FreeMonoid.ofList v) f).symm

/-- The comparison of two series depends only on the first term in which they differ. -/
theorem seriesLT_of_component_sub_eq {d : ℕ} {f g f' g' : GradedCompletion (gradedPart ℤ X)}
    (hd : g - f ∈ degreeGE (gradedPart ℤ X) d) (hne : component (gradedPart ℤ X) d (g - f) ≠ 0)
    (hd' : g' - f' ∈ degreeGE (gradedPart ℤ X) d)
    (heq : component (gradedPart ℤ X) d (g' - f') = component (gradedPart ℤ X) d (g - f))
    (h : SeriesLT f g) : SeriesLT f' g' := by
  obtain ⟨v, hv, hlt⟩ := h
  have hle : v.length ≤ d := by
    by_contra hgt
    refine hne (component_eq_zero_iff.mpr fun w hw => ?_)
    rw [map_sub, wordCoeffL_eq_wordCoeff, wordCoeffL_eq_wordCoeff,
      hv (FreeMonoid.toList w) (Or.inl ?_), sub_self]
    change w.length < v.length
    omega
  have hlen : v.length = d := by
    refine le_antisymm hle (le_of_not_gt fun hlt' => ?_)
    have := mem_degreeGE_iff.mp hd (FreeMonoid.ofList v) hlt'
    rw [map_sub, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL] at this
    omega
  have key : ∀ w : List X, w.length = d →
      wordCoeff ℤ w g' - wordCoeff ℤ w f' = wordCoeff ℤ w g - wordCoeff ℤ w f := by
    intro w hw
    have := component_eq_component_iff.mp heq (FreeMonoid.ofList w) hw
    rwa [map_sub, map_sub, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL,
      ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL] at this
  refine ⟨v, fun w hw => ?_, by have := key v hlen; omega⟩
  rcases hw with hw | ⟨hw, hw2⟩
  · have := mem_degreeGE_iff.mp hd' (FreeMonoid.ofList w) (hlen ▸ hw)
    rw [map_sub, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL] at this
    omega
  · have := key w (hw.trans hlen)
    have := hv w (Or.inr ⟨hw, hw2⟩)
    omega

omit [LinearOrder X] in
/-- Two different series differ first in some degree. -/
theorem exists_first_component_sub {f g : GradedCompletion (gradedPart ℤ X)} (h : f ≠ g) :
    ∃ d, g - f ∈ degreeGE (gradedPart ℤ X) d ∧ component (gradedPart ℤ X) d (g - f) ≠ 0 := by
  classical
  have hex : ∃ d, component (gradedPart ℤ X) d (g - f) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact h (sub_eq_zero.mp (GradedCompletion.ext fun d => by rw [hall d, map_zero])).symm
  exact ⟨Nat.find hex, mem_degreeGE.mpr fun e he => not_not.mp (Nat.find_min hex he),
    Nat.find_spec hex⟩

/-- Two different series are comparable. -/
theorem seriesLT_trichotomy (f g : GradedCompletion (gradedPart ℤ X)) :
    SeriesLT f g ∨ f = g ∨ SeriesLT g f := by
  classical
  by_cases h : f = g
  · exact Or.inr (Or.inl h)
  obtain ⟨d, hd, hne⟩ := exists_first_component_sub h
  let s : Finset (List X) :=
    ((basisFreeMonoid ℤ X).repr (component (gradedPart ℤ X) d (g - f))).support.image
      FreeMonoid.toList
  have hsne : s.Nonempty := by
    rw [Finset.image_nonempty, Finsupp.support_nonempty_iff]
    exact fun h0 => hne ((LinearEquiv.map_eq_zero_iff _).mp h0)
  obtain ⟨u, hu, hmin⟩ := s.exists_minimal hsne
  have hmem : ∀ w : List X, w ∈ s ↔ w.length = d ∧ wordCoeff ℤ w f ≠ wordCoeff ℤ w g := by
    intro w
    rw [wordCoeff_eq_wordCoeffL, wordCoeff_eq_wordCoeffL, ne_comm (a := wordCoeffL ℤ _ f),
      ← sub_ne_zero, ← map_sub]
    constructor
    · intro hw
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
      rw [Finsupp.mem_support_iff] at hm
      have hlen : m.length = d := by_contra fun hne' => hm (repr_component_eq_zero hne' _)
      exact ⟨hlen, by rwa [FreeMonoid.ofList_toList, wordCoeffL_apply_of_length hlen]⟩
    · rintro ⟨hlen, hw⟩
      refine Finset.mem_image.mpr ⟨FreeMonoid.ofList w, Finsupp.mem_support_iff.mpr ?_, rfl⟩
      rwa [← wordCoeffL_apply_of_length (show (FreeMonoid.ofList w).length = d from hlen)]
  obtain ⟨hlen, hcne⟩ := (hmem u).mp hu
  have hbefore : ∀ w, WordPrecedes w u → wordCoeff ℤ w f = wordCoeff ℤ w g := by
    rintro w (hw | ⟨hw, hw2⟩)
    · have := mem_degreeGE_iff.mp hd (FreeMonoid.ofList w) (hlen ▸ hw)
      rw [map_sub, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL] at this
      omega
    · by_contra hne'
      exact not_le_of_gt hw2 (hmin ((hmem w).mpr ⟨hw.trans hlen, hne'⟩) hw2.le)
  rcases lt_or_gt_of_ne hcne with hlt | hlt
  · exact Or.inl ⟨u, hbefore, hlt⟩
  · exact Or.inr (Or.inr ⟨u, fun w hw => (hbefore w hw).symm, hlt⟩)

/-- Multiplying by series with constant term `1` preserves the comparison. -/
theorem seriesLT_mul_mul {f g a b : GradedCompletion (gradedPart ℤ X)}
    (ha : component (gradedPart ℤ X) 0 a = 1) (hb : component (gradedPart ℤ X) 0 b = 1)
    (h : SeriesLT f g) : SeriesLT (a * f * b) (a * g * b) := by
  have hne : f ≠ g := fun e => seriesLT_irrefl g (e ▸ h)
  obtain ⟨d, hd, hcomp⟩ := exists_first_component_sub hne
  have e : a * g * b - a * f * b = a * (g - f) * b := by rw [mul_sub, sub_mul]
  have h0 : ∀ x : GradedCompletion (gradedPart ℤ X), x ∈ degreeGE (gradedPart ℤ X) 0 := by simp
  have hag : a * (g - f) ∈ degreeGE (gradedPart ℤ X) d := by
    simpa using mul_mem_degreeGE (h0 a) hd
  refine seriesLT_of_component_sub_eq hd hcomp ?_ ?_ h
  · rw [e]
    simpa using mul_mem_degreeGE hag (h0 b)
  · have h1 := component_add_mul_of_mem_degreeGE hag (h0 b)
    have h2 := component_add_mul_of_mem_degreeGE (h0 a) hd
    rw [add_zero] at h1
    rw [zero_add] at h2
    rw [e, h1, h2, ha, hb, one_mul, mul_one]

/-- The Magnus expansion of a group element has constant term `1`. -/
theorem component_zero_magnus {Y : Type*} (g : FreeGroup Y) :
    component (gradedPart ℤ Y) 0
      (magnus ℤ Y g : (GradedCompletion (gradedPart ℤ Y))ˣ) = 1 := by
  induction g using FreeGroup.induction_on with
  | one => rw [_root_.map_one, Units.val_one, component_zero_one]
  | of x => rw [component_magnus_of, ite_eq_left rfl]
  | inv_of x ih => rw [component_magnus_of_inv, pow_zero]
  | mul g h hg hh => rw [_root_.map_mul, Units.val_mul, component_zero_mul, hg, hh, one_mul]

/-- The order on the free group is trichotomous. -/
theorem magnus_seriesLT_trichotomy (u v : FreeGroup X) :
    SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val ∨ u = v ∨
      SeriesLT (magnus ℤ X v).val (magnus ℤ X u).val :=
  (seriesLT_trichotomy _ _).imp_right (Or.imp_left fun h =>
    magnus_injective ℤ X (Units.ext h))

/-- The order on the free group is invariant under multiplication on the left. -/
theorem magnus_seriesLT_mul_left (g : FreeGroup X) {u v : FreeGroup X}
    (h : SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val) :
    SeriesLT (magnus ℤ X (g * u)).val (magnus ℤ X (g * v)).val := by
  simpa using seriesLT_mul_mul (component_zero_magnus g) component_zero_one h

/-- The order on the free group is invariant under multiplication on the right. -/
theorem magnus_seriesLT_mul_right (g : FreeGroup X) {u v : FreeGroup X}
    (h : SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val) :
    SeriesLT (magnus ℤ X (u * g)).val (magnus ℤ X (v * g)).val := by
  simpa using seriesLT_mul_mul component_zero_one (component_zero_magnus g) h

omit [LinearOrder X] in
/-- The linear term of the Magnus expansion is additive on products. -/
theorem component_one_magnus_sub_one_mul (g h : FreeGroup X) :
    component (gradedPart ℤ X) 1 ((magnus ℤ X (g * h)).val - 1) =
      component (gradedPart ℤ X) 1 ((magnus ℤ X g).val - 1) +
        component (gradedPart ℤ X) 1 ((magnus ℤ X h).val - 1) := by
  have hm : ∀ x : FreeGroup X, (magnus ℤ X x).val - 1 ∈ degreeGE (gradedPart ℤ X) 1 := by
    intro x
    rw [mem_degreeGE]
    intro d hd
    obtain rfl : d = 0 := by omega
    rw [map_sub, component_zero_magnus, component_zero_one, sub_self]
  rw [_root_.map_mul, Units.val_mul]
  exact component_mul_of_sub_one_mem_degreeGE one_pos (hm g) (hm h)

omit [LinearOrder X] in
/-- An endomorphism that is the identity on the abelianisation keeps the first non-zero term of
the expansion of the group algebra: on the `n`-th power of the augmentation ideal it keeps the
term of degree `n`. -/
theorem component_magnusAlg_mapDomain {φ : FreeGroup X →* FreeGroup X}
    (hφ : ∀ x, component (gradedPart ℤ X) 1 ((magnus ℤ X (φ (of x))).val - 1) =
      component (gradedPart ℤ X) 1 ((magnus ℤ X (of x)).val - 1))
    {n : ℕ} {y : MonoidAlgebra ℤ (FreeGroup X)} (hy : y ∈ CatLib.GroupAlgebra.augPow ℤ (FreeGroup X) n) :
    magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ y) ∈ degreeGE (gradedPart ℤ X) n ∧
      component (gradedPart ℤ X) n (magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ y)) =
        component (gradedPart ℤ X) n (magnusAlg ℤ X y) := by
  have hg : ∀ g, component (gradedPart ℤ X) 1 (magnus ℤ X (φ g)).val =
      component (gradedPart ℤ X) 1 (magnus ℤ X g).val := by
    intro g
    rw [← sub_left_inj (a := component (gradedPart ℤ X) 1 (1 : GradedCompletion (gradedPart ℤ X))),
      ← map_sub, ← map_sub]
    induction g using FreeGroup.induction_on with
    | one => rw [_root_.map_one]
    | of x => exact hφ x
    | inv_of x ih =>
      have h1 := component_one_magnus_sub_one_mul (φ (of x)) (φ (of x))⁻¹
      have h2 := component_one_magnus_sub_one_mul (of x) (of x)⁻¹
      rw [mul_inv_cancel, ih] at h1
      rw [mul_inv_cancel] at h2
      rw [_root_.map_inv]
      exact add_left_cancel (h1.symm.trans h2)
    | mul a b ha hb =>
      rw [_root_.map_mul, component_one_magnus_sub_one_mul, component_one_magnus_sub_one_mul,
        ha, hb]
  have haug : ∀ c, CatLib.GroupAlgebra.aug ℤ (FreeGroup X) (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ c) =
      CatLib.GroupAlgebra.aug ℤ (FreeGroup X) c := by
    intro c
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g r => simp
  induction n generalizing y with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [component_zero_magnusAlg, component_zero_magnusAlg, haug]
  | succ n ih =>
    rw [CatLib.GroupAlgebra.augPow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have hlin : ∀ c, component (gradedPart ℤ X) 1
          (magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ c)) =
            component (gradedPart ℤ X) 1 (magnusAlg ℤ X c) := by
        intro c
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single g r =>
          rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
            magnusAlg_single, magnusAlg_single, map_smul, map_smul, hg]
      have hA : magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ a) ∈
          degreeGE (gradedPart ℤ X) 1 := by
        rw [mem_degreeGE]
        intro d hd
        obtain rfl : d = 0 := by omega
        rw [component_zero_magnusAlg, haug, CatLib.GroupAlgebra.mem_augSub.mp ha, map_zero]
      obtain ⟨hB, hBc⟩ := ih hb
      rw [add_comm n 1, _root_.map_mul (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ),
        _root_.map_mul (magnusAlg ℤ X), _root_.map_mul (magnusAlg ℤ X)]
      refine ⟨mul_mem_degreeGE hA hB, ?_⟩
      rw [component_add_mul_of_mem_degreeGE hA hB,
        component_add_mul_of_mem_degreeGE (magnusAlg_mem_degreeGE_one ℤ X ha)
          (magnusAlg_mem_degreeGE ℤ X hb), hlin, hBc]
    | add a _ b _ ha hb =>
      simp only [map_add]
      exact ⟨add_mem ha.1 hb.1, by rw [ha.2, hb.2]⟩

omit [LinearOrder X] in
/-- The extension of the Magnus expansion at a group element. -/
theorem magnusAlg_single_one (g : FreeGroup X) :
    magnusAlg ℤ X (MonoidAlgebra.single g 1) = (magnus ℤ X g).val := by
  rw [magnusAlg_single]
  exact one_smul ℤ _

/-- The order on the free group is invariant under an endomorphism that is the identity on the
abelianisation, for instance one that sends every generator to a conjugate of itself. -/
theorem magnus_seriesLT_map {φ : FreeGroup X →* FreeGroup X}
    (hφ : ∀ x, ∃ w, φ (of x) = w * of x * w⁻¹) {u v : FreeGroup X}
    (h : SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val) :
    SeriesLT (magnus ℤ X (φ u)).val (magnus ℤ X (φ v)).val := by
  have hφ' : ∀ x, component (gradedPart ℤ X) 1 ((magnus ℤ X (φ (of x))).val - 1) =
      component (gradedPart ℤ X) 1 ((magnus ℤ X (of x)).val - 1) := by
    intro x
    obtain ⟨w, hw⟩ := hφ x
    have h1 := component_one_magnus_sub_one_mul w w⁻¹
    have h0 := component_one_magnus_sub_one_mul (1 : FreeGroup X) 1
    rw [mul_one, left_eq_add] at h0
    rw [mul_inv_cancel, h0] at h1
    rw [hw, component_one_magnus_sub_one_mul, component_one_magnus_sub_one_mul, add_right_comm,
      ← h1, zero_add]
  have hne : (magnus ℤ X u).val ≠ (magnus ℤ X v).val := fun e => seriesLT_irrefl _ (e ▸ h)
  obtain ⟨d, hd, hcomp⟩ := exists_first_component_sub hne
  let y : MonoidAlgebra ℤ (FreeGroup X) := MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1
  have hy : magnusAlg ℤ X y = (magnus ℤ X v).val - (magnus ℤ X u).val := by
    simp [y, magnusAlg_single_one]
  have hy' : magnusAlg ℤ X (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ y) =
      (magnus ℤ X (φ v)).val - (magnus ℤ X (φ u)).val := by
    rw [map_sub, map_sub]
    simp [magnusAlg_single_one]
  have hmem : y ∈ CatLib.GroupAlgebra.augPow ℤ (FreeGroup X) d := by
    rw [mem_augPow_iff_magnusAlg_mem_degreeGE, hy]
    exact hd
  obtain ⟨h1, h2⟩ := component_magnusAlg_mapDomain hφ' hmem
  rw [hy'] at h1 h2
  rw [hy] at h2
  exact seriesLT_of_component_sub_eq hd hcomp h1 h2 h

end FreeGroup
