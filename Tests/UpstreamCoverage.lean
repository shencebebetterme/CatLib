/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 10:09:54 +08:00
-/
import CatLib.Models.SlTwo.Fusion
import CatLib.Models.TambaraYamagami.Catalog
import CatLib.Models.RankTwo.Tables
import CatLib.Models.RankThree.Tables
import CatLib.Models.RankFour.Catalog
import CatLib.Models.RankFive.Tables
import CatLib.Models.RankSix.Tables

/-! # Coefficient comparisons with PaperLib

The upstream formulas come from PaperLib revision `e40841e3`. See
`docs/upstream-coverage.md` for their declarations and the categorical scope of each
comparison. Each vector sends CatLib's ordered simple labels to the upstream labels.
These checks run with CatLib's own Lean toolchain.
-/

namespace UpstreamCoverage
open CatLib

private def Matches {n : ℕ} {ι : Type} (t : FusionTable n)
    (label : Fin n → ι) (rule : ι → ι → ι → ℕ) : Prop :=
  (∀ i j, label i = label j → i = j) ∧
    ∀ i j k, t i j k = rule (label i) (label j) (label k)

private instance {n : ℕ} {ι : Type} [DecidableEq ι] (t : FusionTable n) (label : Fin n → ι)
    (rule : ι → ι → ι → ℕ) : Decidable (Matches t label rule) := by
  unfold Matches
  infer_instance

-- The multiplicities in ModularFusionRing.ofPointed and ModularFusionRing.fibonacci.
private def pointed {G : Type} [Add G] [DecidableEq G] (a b c : G) : ℕ := if a + b = c then 1 else 0

private abbrev cyclic (n : ℕ) [NeZero n] := pointed (G := Fin n)

private def fibonacci (a b c : Bool) : ℕ :=
  match a, b, c with
  | false, false, false | false, true, true | true, false, true
  | true, true, false | true, true, true => 1
  | _, _, _ => 0

-- The Deligne product multiplies the structure constants of the two factors.
private def product {ι κ : Type} (f : ι → ι → ι → ℕ) (g : κ → κ → κ → ℕ)
    (a b c : ι × κ) : ℕ := f a.1 b.1 c.1 * g a.2 b.2 c.2

private theorem matches_tambaraYamagami {n : ℕ} {A : Type} [AddGroup A] [DecidableEq A]
    {t : FusionTable n} (e : Fin n ≃ TambaraYamagami.Label A) (h : t = TambaraYamagami.table e) :
    Matches t e TambaraYamagami.fusion := ⟨fun _ _ h => e.injective h, fun _ _ _ => by rw [h]; rfl⟩

example : Matches (RankTwo.table 0) id (cyclic 2) := by decide +kernel
example : Matches (RankTwo.table 1) ![false, true] fibonacci := by decide +kernel

example : Matches (RankThree.table .pointed) id (cyclic 3) := by decide +kernel
example : Matches (RankThree.table .ising) ![0, 1, 2] (SlTwo.fusionCoeff 2) := by decide +kernel
example : Matches (RankThree.table .repS3) ![0, 2, 4] (SlTwo.fusionCoeff 4) := by decide +kernel
example : Matches (RankThree.table .evenSU2Five) ![0, 2, 4] (SlTwo.fusionCoeff 5) := by decide +kernel

example : Matches RankFour.Model.kleinFour.table ![(0, 0), (1, 0), (0, 1), (1, 1)]
    (product (cyclic 2) (cyclic 2)) := by decide +kernel
example : Matches RankFour.Model.cyclicFour.table ![0, 2, 1, 3] (cyclic 4) := by decide +kernel
example : Matches RankFour.Model.fibonacciTimesC2.table
    ![(false, 0), (false, 1), (true, 1), (true, 0)] (product fibonacci (cyclic 2)) := by decide +kernel
example : Matches RankFour.Model.fibonacciSquared.table
    ![(false, false), (true, false), (false, true), (true, true)]
    (product fibonacci fibonacci) := by decide +kernel
example : Matches RankFour.Model.adjointSU2Level6.table ![0, 6, 2, 4] (SlTwo.fusionCoeff 6) := by decide +kernel
example : Matches RankFour.Model.adjointSU2Level7.table ![0, 6, 4, 2] (SlTwo.fusionCoeff 7) := by decide +kernel
example : Matches RankFour.Model.tambaraYamagamiC3.table TambaraYamagami.cyclicThreeLabels TambaraYamagami.fusion :=
  matches_tambaraYamagami _ TambaraYamagami.cyclicThree_table

example : Matches (RankFive.table .vecC5) id (cyclic 5) := by decide +kernel
example : Matches (RankFive.table .su2Level4) ![0, 1, 2, 3, 4] (SlTwo.fusionCoeff 4) := by decide +kernel
example : Matches (RankFive.table .adjointSU2Level8) ![0, 2, 4, 6, 8] (SlTwo.fusionCoeff 8) := by decide +kernel
example : Matches (RankFive.table .adjointSU2Level9) ![0, 2, 4, 6, 8] (SlTwo.fusionCoeff 9) := by decide +kernel
example : Matches (RankFive.table .tyC4) TambaraYamagami.cyclicFourLabels TambaraYamagami.fusion :=
  matches_tambaraYamagami _ TambaraYamagami.cyclicFour_table
example : Matches (RankFive.table .tyKlein) TambaraYamagami.kleinFourLabels TambaraYamagami.fusion :=
  matches_tambaraYamagami _ TambaraYamagami.kleinFour_table

example : Matches (RankSix.table .m1_6) ![0, 1, 5, 4, 2, 3] (cyclic 6) := by decide +kernel
example : Matches (RankSix.table .m1_23) ![0, 5, 1, 3, 2, 4] (SlTwo.fusionCoeff 5) := by decide +kernel
example : Matches (RankSix.table .m1_24) ![0, 10, 8, 6, 4, 2] (SlTwo.fusionCoeff 10) := by decide +kernel
example : Matches (RankSix.table .m1_34) ![0, 10, 8, 4, 6, 2] (SlTwo.fusionCoeff 11) := by decide +kernel
example : Matches (RankSix.table .m1_7) TambaraYamagami.cyclicFiveLabels TambaraYamagami.fusion :=
  matches_tambaraYamagami _ TambaraYamagami.cyclicFive_table

example : Matches (RankSix.table .m1_20) ![(0, 0), (1, 0), (1, 2), (0, 1), (1, 1), (0, 2)]
    (product (cyclic 2) (SlTwo.fusionCoeff 2)) := by decide +kernel
example : Matches (RankSix.table .m1_21) ![(0, 0), (1, 0), (1, 4), (1, 2), (0, 2), (0, 4)]
    (product (cyclic 2) (SlTwo.fusionCoeff 4)) := by decide +kernel
example : Matches (RankSix.table .m1_11)
    ![(false, 0), (false, 1), (false, 2), (true, 2), (true, 1), (true, 0)]
    (product fibonacci (cyclic 3)) := by decide +kernel
example : Matches (RankSix.table .m1_36)
    ![(false, 0), (true, 0), (false, 2), (false, 1), (true, 1), (true, 2)]
    (product fibonacci (SlTwo.fusionCoeff 2)) := by decide +kernel
example : Matches (RankSix.table .m1_37)
    ![(false, 0), (true, 0), (false, 4), (false, 2), (true, 2), (true, 4)]
    (product fibonacci (SlTwo.fusionCoeff 4)) := by decide +kernel
example : Matches (RankSix.table .m1_38)
    ![(false, 0), (true, 0), (false, 4), (false, 2), (true, 2), (true, 4)]
    (product fibonacci (SlTwo.fusionCoeff 5)) := by decide +kernel

end UpstreamCoverage
