/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:26:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerNilpotence

/-! # Solvability in prime-power dimension

The tower in EGNO 9.14.3 consists of cyclic extensions inside the original
category. Taking the identity Morita equivalence gives the prime-power case
of the categorical Burnside theorem (EGNO 9.15.9).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

/-- A cyclic tower in the category itself is a witness to solvability. -/
theorem solvable_of_cyclicallyNilpotent {k C : Type*} [Field k] [Category* C]
    [FusionCategory k C] (tower : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C)) :
    IsSolvableFusion k C :=
  ⟨{ carrier := C, fusion := inferInstance }, tower, HaveEquivalentCenters.refl k C⟩

/-- The prime-power case of EGNO 9.15.9 over ℂ, including dimension one. -/
theorem solvable_of_primePower {C : Type*} [Category* C] [FusionCategory ℂ C]
    {p n : ℕ} (hp : p.Prime) (dim : fusionGlobalFPDim (C := C) ℂ = ((p ^ n : ℕ) : ℝ)) :
    IsSolvableFusion ℂ C := by
  let := SimpleClass.fintype ℂ C
  apply solvable_of_cyclicallyNilpotent
  simpa only [ClosedSimpleClasses.property_top] using cyclicallyNilpotent_of_primePower hp
    (⊤ : ClosedSimpleClasses ℂ C) (ClosedSimpleClasses.fpDim_top.trans dim)

end CatLib
