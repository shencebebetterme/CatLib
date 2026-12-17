/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:51:13 +08:00
-/
module

public import CatLib.NumberTheory.RankUnitEquation
import DiophantineApproximation.UnitEquationSeveral

/-!
# Finiteness of proper unit equations over a number field

For a finitely generated subgroup `Γ ≤ Kˣ`, the equation `∑ᵢ xᵢ = 1` in `Γ`
has finitely many solutions without nonempty vanishing subsums. The proof
uses the several-variable unit equation theorem formalized by Ralf Stephan
in *Subspace Theorems*, `DiophantineApproximation.UnitEquationSeveral`,
following Bombieri and Gubler, *Heights in Diophantine Geometry*, §7.4.

See also Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular
categories*, Theorem 3.19.
-/

@[expose] public section
namespace CatLib

/-- Proper unit solutions are finite for every finite index type. The subgroup
can be any finitely generated subgroup of the units of a number field. -/
theorem finite_properUnitSolutions {K : Type*} [Field K] [NumberField K]
    (G : Subgroup Kˣ) (hG : G.FG) (I : Type*) [Fintype I] :
    (properUnitSolutions G I).Finite := by
  let forget : (I → G) → I → Kˣ := fun x i => (x i).val
  refine Set.Finite.of_injOn (f := forget) ?_ ?_
    (NumberField.finite_setOf_sum_mem_eq_one G hG (fun _ : I => 1))
  · rintro x ⟨hs, hns⟩
    exact ⟨fun i => (x i).property, by simpa [forget] using hs,
      fun s h => by simpa [forget] using hns s h⟩
  · exact fun _ _ _ _ e => funext fun i => Subtype.ext (congrFun e i)

end CatLib
