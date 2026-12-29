/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:22:56 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.CharacterRank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Separation by a complete family of Grothendieck characters -/

@[expose] public section
namespace CatLib.Codegree
open CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (χ : SimpleClass C → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ)
include inj

/-- The simple columns of the full character table are independent. -/
theorem independent_columns :
    LinearIndependent ℂ (fun i : SimpleClass C => fun j => χ j (GrothendieckRing.of i.rep)) := by
  classical
  let M := Matrix.of fun (j i : SimpleClass C) => χ j (GrothendieckRing.of i.rep)
  exact (Matrix.linearIndependent_col_iff_isUnit (A := M)).mpr
    (Matrix.linearIndependent_row_iff_isUnit.mp (independent_rows χ inj))

/-- The character values of a virtual object determine its simple coefficients. -/
theorem coefficients_eq (a b : SimpleClass C → ℂ)
    (eq : ∀ j, ∑ i, a i * χ j (GrothendieckRing.of i.rep) =
      ∑ i, b i * χ j (GrothendieckRing.of i.rep)) : a = b := by
  have rel : ∑ i, (a i - b i) • (fun j => χ j (GrothendieckRing.of i.rep)) = 0 := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply] using sub_eq_zero.mpr (eq j)
  funext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (independent_columns χ inj) _ rel i)

end CatLib.Codegree
