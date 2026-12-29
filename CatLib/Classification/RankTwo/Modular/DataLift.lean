/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:57:15 +08:00
-/
module

public import CatLib.Modular.PointedLift
public import CatLib.Classification.RankTwo.FibonacciBraided

/-! # Lifting a rank-two modular-data bijection -/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}
    (e : ModularDataEquiv ℂ r s)

/-- On two simples the vacuum determines the other label. The nonpointed
case uses the full braided classification by its fifth root. -/
theorem lifts_of_rank_two (hm : r.IsModular ℂ) (hc : Nat.card (SimpleClass C) = 2) :
    e.Lifts := by
  by_cases pt : IsPointedTensorCategory (C := C)
  · exact e.lifts_of_pointed hm pt
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci hc).mp pt
  let M := Fibonacci.Numbering.ofTable _ ((e.table hm N.label).trans N.table)
  have hr := (N.ribbon_iff M r s).mpr (e.twist (N.label 1))
  obtain ⟨F,w⟩ := (RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ r s).mpr hr
  refine ⟨F,w,?_⟩
  ext i
  obtain ⟨j,rfl⟩ := N.label.surjective i
  exact congrArg (fun a : Fibonacci.Numbering D => a.label j) (Subsingleton.elim (N.map F.equiv) M)

end CatLib.ModularDataEquiv
