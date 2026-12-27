/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:10:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerTransfer
public import CatLib.FusionCategory.Grading.PrimePowerSolvability

/-! # The cyclic tower over the original field (EGNO 9.14.3)

Apply the transferred grading inside each fusion subcategory. This
constructs the whole tower over the given field of characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]

/-- A closed set of simple labels of prime-power dimension is built by
cyclic extensions from the tensor unit. -/
theorem cyclicallyNilpotent_of_primePower_of_charZero [Fintype (SimpleClass C)] {p n : ℕ}
    (hp : p.Prime) (S : ClosedSimpleClasses k C) (dim : S.fpDim = ((p^n : ℕ) : ℝ)) :
    CyclicallyNilpotentSubcategory S.property := by
  apply cyclicallyNilpotent_of_prime_gradings hp _ S dim
  intro T _ m h
  let := T.fusionCategory
  exact FusionGrading.exists_prime_grading_of_charZero k hp (Nat.succ_ne_zero m) h

/-- EGNO 9.14.3. The category itself is nilpotent. -/
theorem nilpotent_of_primePower_of_charZero {p n : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^n : ℕ) : ℝ)) : IsNilpotentFusion C := by
  let := SimpleClass.fintype k C
  apply nilpotent_of_cyclicallyNilpotent k
  simpa only [ClosedSimpleClasses.property_top] using cyclicallyNilpotent_of_primePower_of_charZero k hp
    (⊤ : ClosedSimpleClasses k C) (ClosedSimpleClasses.fpDim_top.trans dim)

/-- The prime-power case of categorical Burnside (EGNO 9.15.9). -/
theorem solvable_of_primePower_of_charZero {p n : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^n : ℕ) : ℝ)) : IsSolvableFusion k C := by
  let := SimpleClass.fintype k C
  apply solvable_of_cyclicallyNilpotent
  simpa only [ClosedSimpleClasses.property_top] using cyclicallyNilpotent_of_primePower_of_charZero k hp
    (⊤ : ClosedSimpleClasses k C) (ClosedSimpleClasses.fpDim_top.trans dim)

end CatLib
