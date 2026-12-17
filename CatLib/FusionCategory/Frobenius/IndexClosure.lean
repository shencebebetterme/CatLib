/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 10:00:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusIndex
public import CatLib.FusionCategory.Frobenius.LocalIndex
public import CatLib.FusionCategory.Sphericalization.CyclotomicTransfer
public import CatLib.NumberTheory.CyclotomicHouse
public import Mathlib.Topology.GDelta.Basic

/-! # Well-ordering and closure of the index set (Corollary 12.2)

The squares of houses of cyclotomic integers are well ordered by
`CyclotomicMean.squares_isWF`. The closure argument works for any well-ordered subset
of the real line, including unbounded sets and sets with limit points.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory IntermediateField Set
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The statement of [3, Theorem 1.3] in v3, with the house
expressed as the largest absolute value in the Galois orbit. -/
def CyclotomicHouseWellOrdering : Prop :=
  IsWF {r : ℝ | ∃ z : ℂ, IsCyclotomicInteger z ∧ ∃ h : ℝ,
    IsGreatest (Set.range fun σ : ℂ ≃ₐ[ℚ] ℂ => ‖σ z‖) h ∧ r = h ^ 2}

theorem cyclotomicHouseWellOrdering : CyclotomicHouseWellOrdering :=
  CyclotomicMean.squares_isWF

/-- A common ambient set, independent of the categories and of their ranks. -/
def indexValues : Set ℝ := {q | IndexSpectrum q ∧ IsCyclotomicInteger (q : ℂ)}

theorem indexValues_isWF : indexValues.IsWF := by
  rw [isWF_iff_no_descending_seq]
  intro f dec hf
  have mem (n : ℕ) : IndexSpectrum (f n) ∧ IsCyclotomicInteger (f n : ℂ) := hf n
  apply isWF_iff_no_descending_seq.mp cyclotomicHouseWellOrdering (fun n => f n ^ 2)
  · intro i j ij
    exact pow_lt_pow_left₀ (dec ij) (mem j).1.pos.le (by decide)
  intro n
  refine ⟨(f n : ℂ), (mem n).2, f n, ⟨⟨AlgEquiv.refl, ?_⟩, ?_⟩, rfl⟩
  · simp [abs_of_pos (mem n).1.pos]
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨t, ht, le, eq⟩ := (mem n).1.conjugates σ
    simpa [eq, abs_of_nonneg ht] using le

theorem closure_of_wellOrdered {s : Set ℝ} (hs : s.IsWF) :
    (closure s).Countable ∧ IsNowhereDense (closure s) := by
  have gap (x : ℝ) : ∃ y : ℝ, x < y ∧ ∀ z ∈ closure s, x < z → y ≤ z := by
    have step : ∃ y : ℝ, x < y ∧ ∀ z ∈ s, x < z → y ≤ z := by
      by_cases he : (s ∩ Ioi x).Nonempty
      · have h := hs.mono (inter_subset_left (s := s) (t := Ioi x))
        exact ⟨_, (h.min_mem he).2, fun z hz lt => h.min_le he ⟨hz, lt⟩⟩
      exact ⟨x + 1, by linarith, fun z hz lt => (he ⟨z, hz, lt⟩).elim⟩
    obtain ⟨y, lt, least⟩ := step
    refine ⟨y, lt, fun z hz hx => le_of_not_gt fun hy => ?_⟩
    obtain ⟨w, ⟨l, u⟩, hw⟩ := mem_closure_iff.mp hz (Ioo x y) isOpen_Ioo ⟨hx, hy⟩
    exact (least w hw l).not_gt u
  choose y lt upper using gap
  constructor
  · have dis : (closure s).PairwiseDisjoint (fun x => Ioo x (y x)) := by
      intro x hx z hz ne
      apply Set.disjoint_left.mpr
      rintro w ⟨l, u⟩ ⟨l', u'⟩
      rcases ne.lt_or_gt with h | h
      · exact (upper x z hz h).not_gt (l'.trans u)
      exact (upper z x hx h).not_gt (l.trans u')
    exact dis.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun x _ => nonempty_Ioo.mpr (lt x))
  rw [isNowhereDense_iff_forall_notMem_nhds, closure_closure]
  intro x _ h
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨z, xz, zu⟩ := exists_between (lt_min hu (lt x))
  exact (upper x z (sub ⟨hl.trans xz, (lt_min_iff.mp zu).1⟩) xz).not_gt (lt_min_iff.mp zu).2

/-- Corollary 12.2 for any collection of indices and normalized mass sums
from any categories, via the two membership theorems below. -/
theorem corollary12_2 {s : Set ℝ} (sub : s ⊆ indexValues) :
    s.IsWF ∧ (closure s).Countable ∧ IsNowhereDense (closure s) := by
  have h := indexValues_isWF.mono sub
  exact ⟨h, closure_of_wellOrdered h⟩

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]

/-- Integrality of the entire sum suffices. The denominators need not
be units in the cyclotomic ring. -/
theorem indexValues_of_sum {ι : Type*} (s : Finset ι) (A B : ι → C)
    {q : ℝ} (h : IndexSpectrum q)
    (eq : q = ∑ i ∈ s, fusionFPDim ℂ (A i) / fusionFPDim ℂ (B i)) : q ∈ indexValues := by
  obtain ⟨n, ζ, hn, prim, mem⟩ := FusionCategory.fusionFPDim_cyclotomic ℂ C
  have sub : Algebra.adjoin ℤ ({ζ} : Set ℂ) ≤ (ℚ⟮ζ⟯.toSubalgebra.restrictScalars ℤ) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self ℚ ζ))
  have field (X : C) : (fusionFPDim ℂ X : ℂ) ∈ ℚ⟮ζ⟯ := sub (mem X)
  refine ⟨h, isCyclotomicInteger_iff_integral_and_field.mpr
    ⟨(isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr h.integral, n, ζ, hn, prim,
      adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)⟩⟩
  rw [eq, Complex.ofReal_sum]
  exact sum_mem fun i _ => by rw [Complex.ofReal_div]; exact div_mem (field _) (field _)

theorem frobenius_index_mem {A B : C} [MonObj A] [MonObj B] [ComonObj A] [ComonObj B]
    (f : B ⟶ A) [IsMonHom f]
    (a : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (b : Module.finrank ℂ (𝟙_ C ⟶ B) = 1)
    (ha : IsFrobeniusAlgebraObject A) (hb : IsFrobeniusAlgebraObject B) :
    fusionFPDim ℂ A / fusionFPDim ℂ B ∈ indexValues :=
  indexValues_of_sum {()} (fun _ => A) (fun _ => B) (frobenius_index_spectrum f a b ha hb) (by simp)

open Local in
theorem normalizedMass_sum_mem {M : Type*} [Category.{0} M] [Abelian M] [Linear ℂ M]
    [FiniteAbelianCategory ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (J : ι → M) [∀ i, Simple (J i)] :
    (∑ i ∈ s, normalizedMass E ss d (J i)) ∈ indexValues := by
  let H := fun i => ModuleInternalHom.fusionObject (C := C) ℂ (J i) (J i)
  apply indexValues_of_sum s H (fun i => (E.supportedPart (H i)).obj)
  · exact IndexSpectrum.sum hs (fun i _ => normalizedMass_spectrum E hd irr ss norm (J i))
  exact Finset.sum_congr rfl fun i _ =>
    (normalizedMass_formula E hd irr ss norm (J i)
      (ModuleInternalHom.fusionWitness (C := C) ℂ (J i) (J i))).1

end CatLib.Frobenius
