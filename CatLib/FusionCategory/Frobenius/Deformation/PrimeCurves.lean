/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:15:31 +08:00
-/
module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! # One-dimensional quotients through a closed point

A prime ideal maximal among those avoiding a given element gives a
curve in the local spectrum. The proof uses prime avoidance and
Krull's principal ideal theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Every nonzero ideal contains a power of the maximal ideal. -/
def Curve (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ b : R, b ≠ 0 → ∃ n : ℕ, maximalIdeal R ^ n ≤ Ideal.span {b}

scoped instance (priority := 90) quotient_local {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [Nontrivial (A ⧸ I)] : IsLocalRing (A ⧸ I) :=
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

scoped instance (priority := 90) quotient_hom {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [Nontrivial (A ⧸ I)] : IsLocalHom (Ideal.Quotient.mk I) :=
  IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective

variable [IsDomain R]

theorem height_one {a : R} (ha : a ≠ 0)
    (h : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → a ∈ p) (m : a ∈ maximalIdeal R) :
    (maximalIdeal R).height ≤ 1 := by
  let I : Ideal R := Ideal.span {a}
  have f := I.finite_minimalPrimes_of_isNoetherianRing R
  have covers : (maximalIdeal R : Set R) ⊆ ⋃ p ∈ I.minimalPrimes, (p : Set R) := by
    intro x hx
    by_cases z : x = 0
    · obtain ⟨p,v,_⟩ := Ideal.exists_minimalPrimes_le (J := maximalIdeal R)
        (show I ≤ _ from (Ideal.span_singleton_le_iff_mem _).mpr m)
      exact Set.mem_iUnion₂.mpr ⟨p,v,z ▸ p.zero_mem⟩
    obtain ⟨p,v,u⟩ := Ideal.exists_minimalPrimes_le (J := maximalIdeal R)
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    have := v.isPrime
    have t := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ v
    have e := (Ideal.span_singleton_le_iff_mem _).mp v.le
    have b : p ≠ ⊥ := by rintro rfl; exact z e
    have k : I ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr (h p v.isPrime b)
    have d : 1 ≤ I.height := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha)
    exact Set.mem_iUnion₂.mpr ⟨p,Ideal.mem_minimalPrimes_of_height_le k (t.trans d),e⟩
  obtain ⟨p,v,u⟩ := (Ideal.subset_union_prime_finite f (f := id) ⊥ ⊥
    (fun p u _ _ => u.isPrime)).mp covers
  exact (Ideal.height_mono u).trans (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ v)

theorem curve_of_height (h : (maximalIdeal R).height ≤ 1) : Curve R := by
  intro b hb
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro p ⟨le,x⟩
  refine (Ideal.eq_of_le_of_height_le p (le_maximalIdeal x.ne_top) ?_).symm.le
  exact h.trans ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hb)).trans (Ideal.height_mono le))


omit [IsDomain R] in
theorem through {p : Ideal R} [p.IsPrime] {a : R} (ha : a ∉ p) (m : a ∈ maximalIdeal R) :
    ∃ (q : Ideal R) (_ : q.IsPrime), p ≤ q ∧ a ∉ q ∧ Curve (R ⧸ q) := by
  let D : Set (Ideal R) := {q | q.IsPrime ∧ p ≤ q ∧ a ∉ q}
  obtain ⟨q,⟨hq,le,z⟩,t⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) D ⟨p,inferInstance,le_rfl,ha⟩
  refine ⟨q,hq,le,z,curve_of_height (height_one (a := Ideal.Quotient.mk q a) ?_ ?_ ?_)⟩
  · exact mt Ideal.Quotient.eq_zero_iff_mem.mp z
  · intro s hs ns
    by_contra h
    let J := s.comap (Ideal.Quotient.mk q)
    have j : q ≤ J := fun x u => show Ideal.Quotient.mk q x ∈ s from
      (Ideal.Quotient.eq_zero_iff_mem.mpr u).symm ▸ s.zero_mem
    have e : J ≤ q := Classical.byContradiction fun u =>
      t J ⟨hs.comap _,le.trans j,h⟩ (lt_of_le_not_ge j u)
    apply ns
    apply eq_bot_iff.mpr
    intro x v
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (e v)
  rwa [← maximalIdeal_comap (Ideal.Quotient.mk q)] at m

omit [IsDomain R] in
theorem quotient_finite [Finite (ResidueField R)] {I : Ideal R}
    {n : ℕ} (h : maximalIdeal R ^ n ≤ I) : Finite (R ⧸ I) := by
  have : Finite (R ⧸ maximalIdeal R) := inferInstanceAs (Finite (ResidueField R))
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective h)
end CatLib.Frobenius.Deformation
