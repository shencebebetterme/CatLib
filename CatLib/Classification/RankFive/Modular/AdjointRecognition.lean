/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:07:03 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointSkein
public import CatLib.FusionCategory.Braid.RibbonComparison
public import CatLib.FusionCategory.BraidedResize
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Braided and ribbon classification of the adjoint A₂ rule

No labeling is required of the equivalence. A change of labels can swap
the two non-self-dual objects, but these have the same twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} {f : Fin 5 ≃ SimpleClass D}
    (h : categoryTable ℂ e = rule) (k : categoryTable ℂ f = rule)
    (r : RibbonStructure C) (s : RibbonStructure D)
include h

private theorem small_model :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : BraidedFusionCategory ℂ A)
      (a : Fin 5 ≃ SimpleClass A), categoryTable ℂ a = rule ∧ IsBraidedEquivalent ℂ C A := by
  obtain ⟨A,c,u,⟨F⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  exact ⟨A,c,u,_,(categoryTable_of_equivalence (k:=ℂ) F.symm.equiv e).trans h,
    (isBraidedEquivalent_iff_nonempty ℂ C A).mpr ⟨F.symm⟩⟩

include k

theorem twist_invariant (w : IsBraidedEquivalent ℂ C D) :
    twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3) := by
  let := unique_pivot h
  obtain ⟨F⟩ := (isBraidedEquivalent_iff_nonempty ℂ C D).mp w
  let a := e.trans (SimpleClass.equivOfEquivalence F.equiv)
  have ha : categoryTable ℂ a = rule := (categoryTable_of_equivalence F.equiv e).trans h
  have eq : twistScalar ℂ r (e 3) = twistScalar ℂ s (a 3) :=
    (r.map_at_simple_iff s F (SimpleClass.mapRepIso F.equiv.functor (e 3)).symm).mp
      (r.map_of_unique_pivot s F.equiv.functor _)
  rw [eq]
  rcases generator ha k with x|x
  · rw [x]
  rw [x,twist_four k s]

/-- Comparison at arbitrary object and morphism universes. -/
theorem braided_iff :
    IsBraidedEquivalent ℂ C D ↔ twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3) := by
  refine ⟨twist_invariant h k r s,fun w => ?_⟩
  obtain ⟨A,c,u,a,ha,F⟩ := small_model h
  obtain ⟨B,d,v,b,hb,G⟩ := small_model k
  obtain ⟨p⟩ := ribbon ha
  obtain ⟨q⟩ := ribbon hb
  rw [twist_invariant h ha r p F,twist_invariant k hb s q G] at w
  exact F.trans (((isBraidedEquivalent_iff_nonempty ℂ A B).mpr
    (compare_small ha p hb q w)).trans G.symm)

theorem ribbon_iff : IsRibbonEquivalent ℂ r.θ s.θ ↔
    twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3) := by
  let := unique_pivot h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (braided_iff h k r s)

end CatLib.AdjointThreeFour
