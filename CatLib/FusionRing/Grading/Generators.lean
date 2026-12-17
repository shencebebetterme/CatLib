/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:08:56 +08:00
-/
module

public import CatLib.FusionRing.Grading.Subgroups

/-! # Detecting generation in nilpotent based rings

The commutator of a closed support in a commutative based ring consists
exactly of the labels `i` for which `i iᘁ` is supported there. Passing to
this larger support shortens the upper central tower by one. This gives
the generation test of Natale, arXiv:1110.1686, Theorem 2.1.
-/

@[expose] public section
namespace CatLib.BasedRingData

variable {ι A : Type*} [Ring A] (B : BasedRingData ι A)

/-- Closure of the generators of `Sᶜᵒ` already holds before applying `Generated`. -/
theorem closed_commutator_generators
    (comm : ∀ i j, B.basis i * B.basis j = B.basis j * B.basis i)
    {S : Set ι} (hs : B.IsClosedSupport S) :
    B.IsClosedSupport {i | ∀ l, B.Occurs i (B.dual i) l → l ∈ S} := by
  have swap {i j l} (h : B.Occurs i j l) : B.Occurs j i l := by
    unfold PositiveBasis.Occurs PositiveBasis.coeff
    rw [comm j i]
    exact h
  constructor
  · intro i hi l hl
    exact hs.mul (hs.unit hi) (hs.dual (hs.unit hi)) hl
  · intro i hi l hl
    rw [B.dual_involutive] at hl
    exact hi l (swap hl)
  · intro i j k hi hj hk l hl
    -- Move from k kᘁ to (i j) (jᘁ iᘁ), then to (j jᘁ) (i iᘁ).
    obtain ⟨a, ha, hal⟩ := (B.occurs_assoc k (B.dual j) (B.dual i) l).mpr
      ⟨B.dual k, (B.occurs_dual i j k).mpr hk, hl⟩
    obtain ⟨b, hb, hba⟩ := (B.occurs_assoc i j (B.dual j) a).mp ⟨k, hk, ha⟩
    obtain ⟨c, hc, hcl⟩ := (B.occurs_assoc b i (B.dual i) l).mp ⟨a, swap hba, hal⟩
    exact hs.mul (hj b hb) (hi c hc) hcl

/-- In a commutative based ring, `i ∈ Sᶜᵒ` iff every summand of `i iᘁ` lies in `S`. -/
theorem mem_commutatorSupport_iff
    (comm : ∀ i j, B.basis i * B.basis j = B.basis j * B.basis i)
    {S : Set ι} (hs : B.IsClosedSupport S) (i : ι) :
    i ∈ B.commutatorSupport S ↔ ∀ l, B.Occurs i (B.dual i) l → l ∈ S :=
  ⟨fun h => B.generated_subset (B.closed_commutator_generators comm hs) Set.Subset.rfl h,
    fun h => .of_mem h⟩

/-- A closed support meeting each universal degree in a nilpotent commutative
based ring is the whole basis, `S = Set.univ`. -/
theorem eq_univ_of_meets_degrees (nil : B.IsNilpotent)
    (comm : ∀ i j, B.basis i * B.basis j = B.basis j * B.basis i)
    {S : Set ι} (hs : B.IsClosedSupport S)
    (meets : ∀ g, ∃ i ∈ S, B.universalGrading.degree i = g) : S = Set.univ := by
  obtain ⟨hu, n, hn⟩ := nil
  have tower : B.upperCentralSeries n ⊆ S := by
    rw [hn]
    intro i hi
    exact hs.unit (by rw [← show B.basis i = 1 from hi]; simp)
  clear hn
  induction n generalizing S with
  | zero => exact Set.eq_univ_of_univ_subset tower
  | succ n ih =>
    let T : Set ι := {i | ∀ l, B.Occurs i (B.dual i) l → l ∈ S}
    have inc : S ⊆ T := fun _ hi _ hl => hs.mul hi (hs.dual hi) hl
    have top : T = Set.univ := by
      apply ih (B.closed_commutator_generators comm hs)
      · intro g
        obtain ⟨i, hi, e⟩ := meets g
        exact ⟨i, inc hi, e⟩
      · intro i hi l hl
        exact tower (.of_mem ⟨i, hi, hl⟩)
    have adj : B.adjointSupport Set.univ ⊆ S := by
      apply B.generated_subset hs
      rintro l ⟨i, _, hl⟩
      exact (show i ∈ T by rw [top]; trivial) l hl
    apply Set.eq_univ_of_forall
    intro i
    obtain ⟨j, hj, e⟩ := meets (B.universalGrading.degree i)
    exact B.mem_of_universalDegree_eq hu ⟨S, hs, adj⟩ hj e.symm

/-- The universal degrees of a generating family generate the entire group. -/
theorem closure_degrees_eq_top (hu : B.IsUnital) {s : Set ι}
    (gen : ∀ i, B.Generated s i) :
    Subgroup.closure (B.universalGrading.degree '' s) = ⊤ := by
  let H := Subgroup.closure (B.universalGrading.degree '' s)
  have sub : s ⊆ (B.supportOfSubgroup hu H).val :=
    fun i hi => Subgroup.subset_closure ⟨i, hi, rfl⟩
  apply top_unique
  intro g _
  obtain ⟨i, rfl⟩ := B.universalGrading_faithful hu g
  exact B.generated_subset (B.supportOfSubgroup hu H).property.1 sub (gen i)

/-- In the nilpotent commutative case it suffices to generate the degrees. -/
theorem generated_iff_closure_degrees (nil : B.IsNilpotent)
    (comm : ∀ i j, B.basis i * B.basis j = B.basis j * B.basis i) (s : Set ι) :
    (∀ i, B.Generated s i) ↔ Subgroup.closure (B.universalGrading.degree '' s) = ⊤ := by
  refine ⟨B.closure_degrees_eq_top nil.1, fun h => ?_⟩
  have hs : B.IsClosedSupport (B.Generated s) :=
    ⟨fun hi => .unit hi, fun hi => .dual hi, fun hi hj hk => .mul hi hj hk⟩
  have sub : Subgroup.closure (B.universalGrading.degree '' s) ≤ B.degreeSubgroup nil.1 hs := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, .of_mem hi, rfl⟩
  rw [h] at sub
  have e := B.eq_univ_of_meets_degrees nil comm hs (fun g => sub (Subgroup.mem_top g))
  intro i
  exact (Set.eq_univ_iff_forall.mp e) i

end CatLib.BasedRingData
