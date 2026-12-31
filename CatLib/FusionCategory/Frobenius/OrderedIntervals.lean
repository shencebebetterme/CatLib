/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:17:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MappingIntervals
public import CatLib.FusionCategory.Frobenius.CutGroup

/-! # Interval coordinates on the ordered sphere group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set Disk.Intervals
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
variable {n a b c d e i j : ℕ}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {f : FreePair} {x y : G}

open ArtinBraid Disk Sphere BraidPadding
variable {r : ℕ}

abbrev Pure (n : ℕ) := (endpointPerm n).ker

def band (n a b : ℕ) := Cuts.between n (n-b) (n-a)

theorem band_val (n a b : ℕ) :
    (band n a b).val = Double.arc (strand n) (n-b) (n-a) := by
  by_cases h : n-b < n-a
  · exact Cuts.between_val h (by omega)
  rw [band,Cuts.between,dite_eq_right (by omega),Double.arc,
    show n-a-(n-b) = 0 by omega,twist,Subgroup.coe_one]

theorem band_eq (l i : ℕ) (h : i+l ≤ n) :
    (band n (n-(i+l)) (n-i)).val = twist (strand n) i l := by
  rw [band_val,Double.arc,show n-(n-i) = i by omega,show n-(n-(i+l))-i = l by omega]

theorem band_disk (n a b : ℕ) : DiskTwist (band n a b).val := by
  rw [band_val]
  exact interval_twist _ _ _ (by omega)

theorem bands (S : Subgroup (Pure n))
    (h : ∀ i j, i ≤ j → j ≤ n → band n i j ∈ S) : S = ⊤ := by
  have le : Pure n ≤ S.map (Pure n).subtype := by
    conv_lhs => rw [Pure,pure_intervals]
    rw [intervals,Subgroup.closure_le]
    rintro g (e|⟨i,l,_,w,rfl⟩)
    · exact e.elim
    exact ⟨_,h (n-(i+l)) (n-i) (by omega) (by omega),band_eq l i w⟩
  apply top_unique
  intro g _
  obtain ⟨t,s,e⟩ := le g.property
  exact (show t = g from Subtype.ext e) ▸ s

def meridian (r n i j : ℕ) : Ordered r n := projection r _ (band n i j)

theorem meridian_order (r n i j : ℕ) : meridian r n i j ^ r = 1 :=
  projection_period r _ _ (band_disk n i j)

theorem meridians (S : Subgroup (Ordered r n))
    (h : ∀ i j, i ≤ j → j ≤ n → meridian r n i j ∈ S) : S = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨t,rfl⟩ := projection_surjective _ _ g
  exact (show t ∈ S.comap (projection r (Pure n)) from by rw [bands (S.comap (projection r (Pure n))) h]; trivial)

def pureLine (n : ℕ) : Intervals (completion (Pure n)) n where
  t a b := incl _ (band n a b)
  nested := by
    intro a b i j ai ij jb bn
    apply Commute.map _ (incl _)
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,band_val,band_val]
    exact ((fromRight (strand_artin n)).nested ai ij jb bn).eq
  apart := by
    intro a b i j ab bi ij jn
    apply Commute.map _ (incl _)
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,band_val,band_val]
    exact ((fromRight (strand_artin n)).apart ab bi ij jn).eq

def project (r n : ℕ) : completion (Pure n) →ₜ* completion (Ordered r n) :=
  (extend_compact ((incl _).comp (projection r (Pure n)))).choose

theorem project_incl (r n : ℕ) (x : Pure n) :
    project r n (incl _ x) = incl _ (projection r _ x) :=
  (extend_compact ((incl _).comp (projection r (Pure n)))).choose_spec x

theorem project_onto (r n : ℕ) : Surjective (project r n) := by
  intro x
  refine (incl_dense _).induction_on x (isCompact_range (project r n).continuous).isClosed ?_
  intro g
  obtain ⟨t,rfl⟩ := projection_surjective _ _ g
  exact ⟨_,project_incl r n t⟩

def ordered (r n : ℕ) := push (project r n) (pureLine n)

theorem ordered_t (r n i j : ℕ) : (ordered r n).t i j = incl _ (meridian r n i j) :=
  project_incl r n _

theorem ordered_period (r n i j : ℕ) : (ordered r n).t i j ^ r = 1 := by
  rw [ordered_t,← map_pow,meridian_order,map_one]

end Association

end CatLib.Frobenius.Growth
