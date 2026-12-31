/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:24:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PointDensity

public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.RingTheory.AdicCompletion.Exactness

/-! # Finding curves of coincidences by Krull's height theorem
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

variable {J : Type*} [Finite J]

theorem cut {p : Ideal R} [p.IsPrime]
    (h : Nat.card J < (maximalIdeal (R ⧸ p)).height)
    (x : J → R) (hx : ∀ i, x i ∈ maximalIdeal R) :
    ∃ (q : Ideal R) (_ : q.IsPrime), p ≤ q ∧ q < maximalIdeal R ∧
      (∀ i, x i ∈ q) ∧ Curve (R ⧸ q) := by
  let π := Ideal.Quotient.mk p
  let y := π ∘ x
  have sub : Ideal.span (range y) ≤ maximalIdeal (R ⧸ p) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change x i ∈ Ideal.comap π (maximalIdeal _)
    rw [maximalIdeal_comap]
    exact hx i
  obtain ⟨s,hs,le⟩ := Ideal.exists_minimalPrimes_le sub
  have := hs.isPrime
  have t := Ideal.height_le_ncard_of_mem_minimalPrimes_span (finite_range y) hs
  have t' : (range y).ncard ≤ Nat.card J := Finite.card_range_le y
  have t'' : ¬ maximalIdeal (R ⧸ p) ≤ s := fun k =>
    h.not_ge ((Ideal.height_mono k).trans (t.trans (by exact_mod_cast t')))
  obtain ⟨a,u,z⟩ := (Set.not_subset (s := (maximalIdeal (R ⧸ p) : Set (R ⧸ p)))
    (t := (s : Set (R ⧸ p)))).mp t''
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  have v : b ∈ maximalIdeal R := by rwa [← maximalIdeal_comap π]
  obtain ⟨q,hq,l,w,c⟩ := through (p := s.comap π) (a := b) z v
  refine ⟨q,hq,?_,lt_of_le_not_ge (le_maximalIdeal hq.ne_top) (fun k => w (k v)),?_,c⟩
  · intro a ha
    exact l (show π a ∈ s from (Ideal.Quotient.eq_zero_iff_mem.mpr ha).symm ▸ s.zero_mem)
  · intro i
    exact l (hs.le (Ideal.subset_span (mem_range_self i : y i ∈ range y)))


theorem complete_quotient [IsAdicComplete (maximalIdeal R) R] (I : Ideal R)
    [Nontrivial (R ⧸ I)] : IsAdicComplete (maximalIdeal (R ⧸ I)) (R ⧸ I) := by
  have h : IsPrecomplete (maximalIdeal R) (R ⧸ I) := by
    apply AdicCompletion.of_surjective_iff.mp
    intro x
    let f := (Ideal.Quotient.mkₐ R I).toLinearMap
    have hf : Surjective f := Ideal.Quotient.mk_surjective
    obtain ⟨a,rfl⟩ := AdicCompletion.map_surjective (maximalIdeal R) hf x
    obtain ⟨b,rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R a
    exact ⟨f b,(AdicCompletion.map_of _ f _).symm⟩
  refine { toIsHausdorff := IsHausdorff.of_isLocalRing _ _ (maximalIdeal.isMaximal _).ne_top
           toIsPrecomplete := ?_ }
  rw [← map_maximalIdeal_of_surjective (algebraMap R (R ⧸ I))
    (show Surjective _ from Ideal.Quotient.mk_surjective)]
  exact IsPrecomplete.map_algebraMap_iff.mpr h
end CatLib.Frobenius.Deformation
