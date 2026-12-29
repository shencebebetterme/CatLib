/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:19:12 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisSign
public import CatLib.Classification.Modular.LowRankCounts
public import CatLib.Classification.RankFour.Modular.FibonacciPointedData

/-! # The two conjugacy classes of Fibonacci times C₂

The common twentieth root of unity simultaneously transports the
Fibonacci twist and the semion twist. The sign of the nontrivial
invertible object is fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FibonacciTimesC2
open CategoryTheory FusionTable FusionCenter RibbonRealization
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

abbrev ModularModel := Modular.{1,0} Model.fibonacciTimesC2.table_laws

def sign (P : ModularModel) : ℂ :=
  ribbonSimpleDimensionOver ℂ P.val.ribbon (P.val.labels 1)

theorem sign_sq (P : ModularModel) : sign P ^ 2 = 1 := by
  let := BraidedFusionCategory.ofExisting ℂ P.val.C
  exact (numbering P.val.toRealization).pointed_dimension_sq P.val.ribbon

theorem sign_conjugate (P : ModularModel) (σ : ℂ ≃+* ℂ) : sign (P.conjugate σ) = sign P :=
  (P.val.conjugate_dimension σ 1).trans (map_sq_one σ (sign_sq P))

theorem orbit_iff (P Q : ModularModel) :
    (∃ σ, P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon) ↔ sign P = sign Q := by
  refine orbit_iff_of_primitive (n := 20)
    (fun X : ModularModel => twistScalar ℂ X.val.ribbon (X.val.labels 2)) sign ?_
    (fun X σ => X.val.conjugate_twistScalar σ 2) sign_conjugate ?_ P Q
  · intro X
    let := BraidedFusionCategory.ofExisting ℂ X.val.C
    exact (numbering X.val.toRealization).mixed_twist_primitive X.val.ribbon X.property
  · intro X Y
    let := BraidedFusionCategory.ofExisting ℂ X.val.C
    let := BraidedFusionCategory.ofExisting ℂ Y.val.C
    exact (numbering X.val.toRealization).ribbon_iff_mixed (numbering Y.val.toRealization)
      X.val.ribbon Y.val.ribbon X.property Y.property

end CatLib.RankFour.FibonacciTimesC2

namespace CatLib.LowRankModular
open CategoryTheory RankFour.FibonacciTimesC2
set_option backward.isDefEq.respectTransparency false

theorem fibonacciTimesC2_orbits :
    EntryOrbits (.ofLaws RankFour.Model.fibonacciTimesC2.table_laws) {8} {8,8} := by
  refine EntryOrbits.of_sign fibonacciTimesC2_counts (by decide) sign sign_sq ?_ orbit_iff
  intro P Q
  let := BraidedFusionCategory.ofExisting ℂ P.val.C
  let := BraidedFusionCategory.ofExisting ℂ Q.val.C
  exact (numbering P.val.toRealization).ribbon_iff_braided_sign (numbering Q.val.toRealization)
    P.val.ribbon Q.val.ribbon

end CatLib.LowRankModular
