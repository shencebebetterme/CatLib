/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:15:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FibonacciFactor
public import CatLib.TensorCategory.Pivotal.Restriction

/-! # Moving natural squared norms to nonnatural ones by a fixed factor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
attribute [local instance] fusionProductCategory
variable {C B : Type 1} [Category.{0} C] [Category.{0} B] [FusionCategory ℂ C] [FusionCategory ℂ B]

theorem self_dual_pair (i : SimpleClass C) (j : SimpleClass B)
    (e : i.rep ≅ i.repᘁ) (f : j.rep ≅ j.repᘁ) :
    let k := pairClasses ℂ C B (i,j)
    Nonempty (k.rep ≅ k.repᘁ) := by
  let c := labelEquiv ℂ C
  let b := labelEquiv ℂ B
  let T := purePairs ℂ C B
  let u : (c (c.symm i)).rep ≅ i.rep := eqToIso (congrArg SimpleClass.rep (c.apply_symm_apply i))
  let v : (b (b.symm j)).rep ≅ j.rep := eqToIso (congrArg SimpleClass.rep (b.apply_symm_apply j))
  let a : (pairClasses ℂ C B (i,j)).rep ≅ T.obj (i.rep,j.rep) :=
    simpleEquivRepIso c b (split_of_isAlgClosed C ℂ) (split_of_isAlgClosed B ℂ)
      (IsMultifusionCategory.semisimple (k := ℂ)) (IsMultifusionCategory.semisimple (k := ℂ))
      (ofFusion ℂ C B) (c.symm i,b.symm j) ≪≫ (ofFusionExteriorIso ℂ C B).app _ ≪≫
      T.mapIso (u.prod v)
  exact ⟨a ≪≫ T.mapIso (e.prod f) ≪≫
    (PivotalTransport.dualComparison (Mat_.embedding (LinearTensorProduct ℂ C B))
      (⟨i.rep,j.rep⟩ : LinearTensorProduct ℂ C B)).symm ≪≫ dualIso a⟩

local notation "F" => Fibonacci.Category
local notation "φ" => (fusionFPDim ℂ Fibonacci.tauLine : ℂ)

/-- The product preserves self-duality, pushes the squared norm out
of ℕ and costs exactly five in the quotient, independently of C. -/
theorem fibonacci_extension (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (self : i.rep ≅ i.repᘁ) {n : ℕ} (pos : 0 < n)
    (norm : squaredNormOfIso ℂ (s i) = n) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : FusionCategory ℂ A)
      (t : ∀ j : SimpleClass A, j.rep ≅ (doubleDual A).obj j.rep) (j : SimpleClass A),
      Nonempty (j.rep ≅ j.repᘁ) ∧ (∀ m : ℕ, squaredNormOfIso ℂ (t j) ≠ m) ∧
      categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ (t j) =
        5 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i)) := by
  let A := FusionProduct ℂ C F
  let := SimpleClass.fintype ℂ A
  let := SimpleClass.fintype ℂ F
  let w := simpleDoubleDualIso (C := A) ℂ
  let u := simpleDoubleDualIso (C := F) ℂ
  let : Simple Fibonacci.tauLine := GradedVec.simple_line ℂ Fibonacci.Label.tau
  let j := SimpleClass.of Fibonacci.tauLine
  let a : j.rep ≅ Fibonacci.tauLine := SimpleClass.repOfIso Fibonacci.tauLine
  have sq : squaredNormOfIso ℂ (u j) = φ^2 := by
    rw [squaredNorm_eq_fpDim_sq Fibonacci.pseudoUnitary,fusionFPDim_iso ℂ a]
  refine ⟨A,inferInstance,inferInstance,w,pairClasses ℂ C F (i,j),
    self_dual_pair i j self (a ≪≫ tauSelfDual ≪≫ dualIso a),?_,?_⟩
  · rw [squaredNorm_pair ℂ i j (s i) (u j) w,norm,sq]
    exact tau_nonintegral pos
  rw [categoricalDim_deligne ℂ s u w,mul_pow,tau_factor,
    squaredNorm_pair ℂ i j (s i) (u j) w,sq,mul_div_mul_comm]
  have nz : φ ^ 2 ≠ 0 := fun h => tau_nonintegral (n := 1) (by decide) 0 (by simp [h])
  rw [mul_div_cancel_right₀ _ nz,mul_comm]

end CatLib.Frobenius.DeligneExchange
