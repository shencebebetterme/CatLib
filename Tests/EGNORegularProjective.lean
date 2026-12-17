/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:17:59 +08:00
-/
import CatLib.TensorCategory.RegularProjective

/-! EGNO 6.1.11–12 for a finite tensor category, with no semisimplicity assumption. -/

open CatLib CategoryTheory MonoidalCategory
open scoped Classical

noncomputable section
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FiniteTensorCategory k C]

example (P : SimpleProjectiveCovers C) :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    letI := Fintype.ofFinite (SimpleClass C)
    (GrothendieckRing.compositionPositiveBasis k).IsRegularElement (P.regularImage k) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  exact P.regularImage_isRegularElement k

example {Q : C} {p : Q ⟶ 𝟙_ C} (hp : IsProjectiveCover p) :
    (Nat.card (SimpleClass C) : ℝ) * FiniteTensorCategory.fpDim k Q ≤
      FiniteTensorCategory.globalFPDim k C :=
  FiniteTensorCategory.card_mul_unitCover_fpDim_le k hp

#print axioms CatLib.SimpleProjectiveCovers.fpDim_eq_dimensionCharacter
#print axioms CatLib.SimpleProjectiveCovers.regularPairing_action
#print axioms CatLib.SimpleProjectiveCovers.regularObject_action
#print axioms CatLib.SimpleProjectiveCovers.cartanMap_action
#print axioms CatLib.SimpleProjectiveCovers.regularImage_pairing
#print axioms CatLib.SimpleProjectiveCovers.regularImage_isRegularElement
#print axioms CatLib.SimpleProjectiveCovers.card_mul_unitCover_fpDim_le
#print axioms CatLib.FiniteTensorCategory.card_mul_unitCover_fpDim_le
