/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:28:12 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectGenerators
public import CatLib.FusionCategory.Grading.FirstOccurrence
public import CatLib.FusionCategory.Grading.DimensionFields

/-! # The fusion graph of a generator in perfect rank five

Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§11, Lemma 11.1 (pp. 20–21). We work in the original basis instead
of passing to a bipartite cover.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C]

section
variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k

/-- Induction from the unit along the edges of a simple generator. -/
theorem IsTensorGenerator.induction_simple {i : SimpleClass C} (gen : IsTensorGenerator i.rep)
    (P : SimpleClass C → Prop) (one : P (fusionUnitClass k))
    (step : ∀ j l : SimpleClass C, P j → fusionMultiplicity k i.rep j.rep l.rep ≠ 0 → P l)
    (l : SimpleClass C) : P l := by
  have h := (isTensorGenerator_iff_powerGenerates k i.rep).mp gen l
  rw [fusionObjectClass_rep] at h
  obtain ⟨n,hn⟩ := h
  induction n generalizing l with
  | zero =>
    rw [pow_zero,← fusionClassBasis_unit k] at hn
    change (fusionClassBasis k).repr (fusionClassBasis k (fusionUnitClass k)) l ≠ 0 at hn
    have e : fusionUnitClass k = l := by
      by_contra ne
      simp [ne] at hn
    exact e ▸ one
  | succ n ih =>
    rw [pow_succ'] at hn
    obtain ⟨a,b,ha,hb,hc⟩ := (B).factor_coord hn
    have e : i = a := by
      by_contra ne
      change (fusionClassBasis k).repr (fusionClassBasis k i) a ≠ 0 at ha
      simp [ne] at ha
    subst a
    apply step b l (ih b hb)
    change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k b) l ≠ 0 at hc
    rwa [fusionClassBasis_mul_coeff,Nat.cast_ne_zero] at hc

end

namespace RankFive
variable [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5)
  (perfect : Subsingleton (Skeleton C)ˣ)
include rank perfect

/-- Each nonunit simple generates under tensor products, sums and subquotients. -/
theorem perfect_generator (i : SimpleClass C) (hi : i ≠ fusionUnitClass ℂ) :
    IsTensorGenerator i.rep := by
  rw [isTensorGenerator_iff_singleton ℂ,i.of_rep,tensorGenerates_iff_generated ℂ]
  have top := perfect_closed rank perfect (ClosedSimpleClasses.generated ℂ {i}) i hi
    (show (fusionBasedRingData (C := C) ℂ).Generated {i} i from .of_mem rfl)
  intro j
  change (ClosedSimpleClasses.generated ℂ {i}).mem j
  rw [top]
  trivial

/-- A nonunit dimension generates the field of all Frobenius–Perron dimensions. -/
theorem perfect_dimension_mem (i : SimpleClass C) (hi : i ≠ fusionUnitClass ℂ) (Y : C) :
    (fusionFPDim ℂ Y : ℂ) ∈ IntermediateField.adjoin ℚ {(fusionFPDim ℂ i.rep : ℂ)} :=
  (perfect_generator rank perfect i hi).fpDim_mem ℂ Y

/-- Every proper set containing the unit has an outgoing edge. -/
theorem perfect_exit (i : SimpleClass C) (hi : i ≠ fusionUnitClass ℂ)
    (s : Finset (SimpleClass C)) (one : fusionUnitClass ℂ ∈ s) (small : s.card < 5) :
    ∃ j ∈ s, ∃ l ∉ s, categoryRule ℂ C i j l ≠ 0 := by
  by_contra! closed
  have all := (perfect_generator rank perfect i hi).induction_simple ℂ (· ∈ s) one
    (fun j l hj nz => by by_contra out; exact nz (closed j hj l out))
  rw [Finset.eq_univ_of_forall all,Finset.card_univ,rank] at small
  exact lt_irrefl _ small

end RankFive
end CatLib
