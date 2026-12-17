/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:45:41 +08:00
-/
module

public import CatLib.Models.RankFour.FibonacciProduct
public import CatLib.Models.GradedHilbert.UnitaryFusion
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # The unitary categorification of the Fibonacci-square based ring -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.FibonacciProduct
open CategoryTheory

/-- Tensor products of the two real Fibonacci change-of-basis matrices
are real orthogonal in the product channel basis. -/
def unitaryModel : GradedHilbert.UnitaryModel Category :=
  GradedHilbert.ofRealRecoupling recoupling (fun a b c d x y => by
    change star (Fibonacci.recoupling.F _ _ _ _ _ _ * Fibonacci.recoupling.F _ _ _ _ _ _)=_
    rw [star_mul,Fibonacci.associator_real,Fibonacci.associator_real,mul_comm]; rfl)

/-- The intrinsic unitary fusion category of graded Hilbert spaces with
the product associator has the Fibonacci-square row as its based ring. -/
theorem unitary_represents : Model.fibonacciSquared.Represents unitaryModel.Category := by
  classical
  let F := unitaryModel.tensorEquivalence
  let : Finite (SimpleClass Category) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass Category)
  let : Finite (SimpleClass unitaryModel.Category) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass unitaryModel.Category)
  obtain ⟨Q⟩ := represents
  let e := Q.indices.trans (SimpleClass.equivOfEquivalence F).symm
  apply (Model.fibonacciSquared.represents_iff (C:=unitaryModel.Category) e).mpr
  rw [←categoryTable_of_equivalence (k:=ℂ) F e]
  exact (Model.fibonacciSquared.represents_iff _).mp ⟨Q⟩

end CatLib.RankFour.FibonacciProduct
