/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:43:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.QuotientPairing
public import CatLib.TensorCategory.DeligneMultiring

/-! # Duals of objects presented by dualizable objects

For an exact tensor bifunctor the cokernel of a map of dualizable
objects has dual the kernel of its mate. This construction only uses
duality on the two terms of the presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MultiringCategory
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
  {X Y Q : C} (f : X ⟶ Y) (p : Y ⟶ Q) [Epi p] (zero : f ≫ p = 0)
  (hp : IsColimit (CokernelCofork.ofπ p zero))

include k hp in
/-- The kernel of the right mate represents the right dual of a cokernel. -/
theorem rightDual_of_presentation [HasRightDual X] [HasRightDual Y] :
    Nonempty (HasRightDual Q) := by
  let K := kernel (fᘁ)
  let i := kernel.ι (fᘁ)
  let := tensorLeft_lex k Q
  let : PreservesFiniteColimits (tensorLeft K) := (tensorLeft_rex k K).1
  have cupZero : (η_ Y (Yᘁ) ≫ p ▷ (Yᘁ)) ≫ Q ◁ (fᘁ) = 0 := by
    rw [Category.assoc, ← whisker_exchange, ← Category.assoc, coevaluation_comp_rightAdjointMate,
      Category.assoc, ← comp_whiskerRight, zero, MonoidalPreadditive.zero_whiskerRight, comp_zero]
  have capZero : K ◁ f ≫ i ▷ Y ≫ ε_ Y (Yᘁ) = 0 := by
    rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← Category.assoc,
      ← comp_whiskerRight, kernel.condition, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  obtain ⟨cup, hc⟩ := KernelFork.IsLimit.lift'
    (isLimitOfHasKernelOfPreservesLimit (tensorLeft Q) (fᘁ)) _ cupZero
  obtain ⟨cap, he⟩ := CokernelCofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ hp (tensorLeft K)) _ capZero
  exact ⟨{ rightDual := K, exact := QuotientPairing.first p i cup cap hc he }⟩

include k hp in
/-- The kernel of the left mate represents the left dual of a cokernel. -/
theorem leftDual_of_presentation [HasLeftDual X] [HasLeftDual Y] :
    Nonempty (HasLeftDual Q) := by
  let K := kernel (ᘁf)
  let i := kernel.ι (ᘁf)
  let := tensorRight_lex k Q
  let : PreservesFiniteColimits (tensorRight K) := (tensorRight_rex k K).1
  have cupZero : (η_ (ᘁY) Y ≫ (ᘁY) ◁ p) ≫ (ᘁf) ▷ Q = 0 := by
    rw [Category.assoc, whisker_exchange, ← Category.assoc, coevaluation_comp_leftAdjointMate,
      Category.assoc, ← whiskerLeft_comp, zero, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  have capZero : f ▷ K ≫ Y ◁ i ≫ ε_ (ᘁY) Y = 0 := by
    rw [← whisker_exchange_assoc, ← leftAdjointMate_comp_evaluation, ← Category.assoc,
      ← whiskerLeft_comp, kernel.condition, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  obtain ⟨cup, hc⟩ := KernelFork.IsLimit.lift'
    (isLimitOfHasKernelOfPreservesLimit (tensorRight Q) (ᘁf)) _ cupZero
  obtain ⟨cap, he⟩ := CokernelCofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ hp (tensorRight K)) _ capZero
  exact ⟨{ leftDual := K, exact := QuotientPairing.second p i cup cap hc he }⟩

end CatLib.MultiringCategory
