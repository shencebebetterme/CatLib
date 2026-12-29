/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:07:03 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleTransport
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

/-- A prescribed matching of labels lifts to a braided equivalence.
In particular the two labels of equal twist can be exchanged. -/
theorem marked_braided (w : twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3)) :
    ∃ F : LinearBraidedEquivalence ℂ C D, ∀ i,
      SimpleClass.equivOfEquivalence F.equiv (e i) = f i := by
  obtain ⟨A,c,u,⟨F⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  obtain ⟨B,d,v,⟨G⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ D
  let a := e.trans (SimpleClass.equivOfEquivalence F.symm.equiv)
  let b := f.trans (SimpleClass.equivOfEquivalence G.symm.equiv)
  have ha : categoryTable ℂ a = rule := (categoryTable_of_equivalence F.symm.equiv e).trans h
  have hb : categoryTable ℂ b = rule := (categoryTable_of_equivalence G.symm.equiv f).trans k
  obtain ⟨p⟩ := ribbon ha
  obtain ⟨q⟩ := ribbon hb
  rw [twist_invariant h ha r p ((isBraidedEquivalent_iff_nonempty ℂ C A).mpr ⟨F.symm⟩),
    twist_invariant k hb s q ((isBraidedEquivalent_iff_nonempty ℂ D B).mpr ⟨G.symm⟩)] at w
  obtain ⟨E,j⟩ := compare_small ha p hb q w
  exact ⟨(F.symm.trans E).trans G,fun i =>
    SimpleClass.transport_label F.symm.equiv G.symm.equiv E.equiv (i:=e i) (j:=f i) (j i)⟩

/-- Comparison at arbitrary object and morphism universes. -/
theorem braided_iff :
    IsBraidedEquivalent ℂ C D ↔ twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3) := by
  refine ⟨twist_invariant h k r s,fun w => ?_⟩
  obtain ⟨F,_⟩ := marked_braided h k r s w
  exact (isBraidedEquivalent_iff_nonempty ℂ C D).mpr ⟨F⟩

theorem ribbon_iff : IsRibbonEquivalent ℂ r.θ s.θ ↔
    twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3) := by
  let := unique_pivot h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (braided_iff h k r s)

end CatLib.AdjointThreeFour
