/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:27:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CubicFactor
public import CatLib.FusionCategory.Frobenius.FibonacciExtension

/-! # Introducing a moving squared norm at bounded cost -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
attribute [local instance] fusionProductCategory
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

theorem cubic_extension (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (self : i.rep ≅ i.repᘁ)
    (outside : ¬ DyadicMotion (squaredNormOfIso ℂ (s i))) (nz : squaredNormOfIso ℂ (s i) ≠ 0) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : FusionCategory ℂ A)
      (t : ∀ j : SimpleClass A, j.rep ≅ (doubleDual A).obj j.rep) (j : SimpleClass A),
      Nonempty (j.rep ≅ j.repᘁ) ∧ DyadicMotion (squaredNormOfIso ℂ (t j)) ∧
      ∃ b : ℂ, IsIntegral ℤ b ∧
        b * (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ (t j)) =
          49 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i)) := by
  let F := EvenSU2Five.Category
  let A := FusionProduct ℂ C F
  let := SimpleClass.fintype ℂ A
  let := SimpleClass.fintype ℂ F
  let w := simpleDoubleDualIso (C := A) ℂ
  let u := simpleDoubleDualIso (C := F) ℂ
  let l : Fin 3 ≃ SimpleClass F := GradedVec.simpleClassEquiv ℂ
  obtain ⟨⟨sd⟩,move,b,int,eq⟩ := cubic_factor l EvenSU2Five.category_table u
  refine ⟨A,inferInstance,inferInstance,w,pairClasses ℂ C F (i,l 2),
    self_dual_pair i _ self sd,?_,b,int,?_⟩
  · rw [squaredNorm_pair ℂ i (l 2) (s i) (u (l 2)) w]
    exact move.mul_of_left outside nz
  rw [categoricalDim_deligne ℂ s u w,mul_pow,squaredNorm_pair ℂ i (l 2) (s i) (u (l 2)) w,
    mul_div_mul_comm,← eq]
  ring

end CatLib.Frobenius.DeligneExchange
