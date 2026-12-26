/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:23:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FibonacciLoop
public import CatLib.FusionCategory.Frobenius.FPGrading
public import CatLib.FusionCategory.Frobenius.FibonacciExtension
public import CatLib.FusionCategory.Frobenius.GradedProduct

/-! # A persistent quadratic constituent at cost five -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct Tower
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
attribute [local instance] fusionProductCategory Abelian.hasFiniteBiproducts
local notation "F" => Fibonacci.Category
local notation "φ" => (fusionFPDim ℂ Fibonacci.tauLine : ℂ)
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
open CategoryTheory.Limits
local notation "N" => fusionMultiplicity ℂ

private theorem unit_hit [Fintype (SimpleClass C)] (i : SimpleClass C) (e : i.rep ≅ i.repᘁ) :
    N i.rep i.rep (fusionUnitClass ℂ).rep ≠ 0 := by
  have dual : i = fusionDualClass ℂ i := by
    let := simple_rightDual ℂ i.rep
    change i = SimpleClass.of (i.repᘁ : C)
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩
  have r := fusionMultiplicity_unit ℂ i i
  rw [ite_eq_left dual] at r
  exact Nat.cast_ne_zero.mp (r.trans_ne one_ne_zero)

private theorem tau_hit (j : SimpleClass F) (e : j.rep ≅ Fibonacci.tauLine) :
    N j.rep j.rep j.rep ≠ 0 := by
  rw [fusionMultiplicity_congr ℂ e e e]
  let Y := Fibonacci.tauLine
  let r : Retract Y (Y ⊗ Y) :=
    (show Retract Y ((𝟙_ F) ⊞ Y) from ⟨biprod.inr,biprod.snd,biprod.inr_snd⟩).trans
      (.ofIso Fibonacci.tauTensorTau.symm)
  let : Simple Y := GradedVec.simple_line ℂ Fibonacci.Label.tau
  have nz : r.i ≠ 0 := by
    intro eq
    exact id_nonzero Y (by rw [← r.retract,eq,zero_comp])
  exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨r.i,nz⟩).ne'

theorem fibonacci_path (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (self : i.rep ≅ i.repᘁ) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : FusionCategory ℂ A) (_ : Fintype (SimpleClass A))
      (j : SimpleClass A), Nonempty (j.rep ≅ j.repᘁ) ∧ Persistent (φ^2) j ∧ ReachesLoop j ∧
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ j) = squaredNormOfIso ℂ (s i) * φ^2 ∧
      categoricalDimOfIso ℂ (simpleDoubleDualIso (C := A) ℂ) ^ 2 /
        squaredNormOfIso ℂ (simpleDoubleDualIso ℂ j) =
        5 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i)) := by
  let A := FusionProduct ℂ C F
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ A
  let := SimpleClass.fintype ℂ F
  let w := simpleDoubleDualIso (C := A) ℂ
  let u := simpleDoubleDualIso (C := F) ℂ
  let : Simple Fibonacci.tauLine := GradedVec.simple_line ℂ Fibonacci.Label.tau
  let j := SimpleClass.of Fibonacci.tauLine
  let a : j.rep ≅ Fibonacci.tauLine := SimpleClass.repOfIso Fibonacci.tauLine
  have sq : squaredNormOfIso ℂ (u j) = φ^2 := by
    rw [squaredNorm_eq_fpDim_sq Fibonacci.pseudoUnitary,fusionFPDim_iso ℂ a]
  let e := pairClasses ℂ C F
  let one := fusionUnitClass (C := C) ℂ
  let h := fusionUnitClassRepIso (C := C) ℂ
  let := RightRigidCategory.rightDual (𝟙_ C)
  let sd : one.rep ≅ one.repᘁ := h ≪≫ (FusionCenter.unitRightDual (C := C)).symm ≪≫ dualIso h
  let td := a ≪≫ tauSelfDual ≪≫ dualIso a
  have repeatHit (x : SimpleClass C) (hx : x.rep ≅ x.repᘁ) :
      N (e (x,j)).rep (e (x,j)).rep (e (one,j)).rep ≠ 0 := by
    rw [show e = pairClasses ℂ C F from rfl,pairMultiplicity]
    exact mul_ne_zero (unit_hit x hx) (tau_hit j a)
  have step (x : SimpleClass C) (hx : x.rep ≅ x.repᘁ) {n : ℕ}
      (path : SquarePath (φ^2) (e (one,j)) n) : SquarePath (φ^2) (e (x,j)) (n+1) := by
    refine .step (repeatHit x hx) (self_dual_pair one j sd td) ?_ path
    change squaredNormOfIso ℂ (w (pairClasses ℂ C F (one,j))) = _
    rw [squaredNorm_pair ℂ one j (s one) (u j) w,sq,norm_eq C s]
    simp [one,IntrinsicSphericalization.simpleDimension_unit]
  have path : Persistent (φ^2) (e (one,j)) := by
    intro n
    induction n with
    | zero => exact .zero _
    | succ n ih => exact step one sd ih
  refine ⟨A,inferInstance,inferInstance,inferInstance,e (i,j),self_dual_pair i j self td,?_,?_,?_,?_⟩
  · rintro (_|n)
    · exact .zero _
    exact step i self (path n)
  · refine .step (repeatHit i self) (.here ⟨self_dual_pair one j sd td,repeatHit one sd,?_⟩)
    have eq : Perron.f (e (one,j)) = fusionFPDim ℂ Fibonacci.tauLine := by
      unfold Perron.f e
      rw [fpDim_pair,fusionFPDim_iso ℂ h,fusionFPDim_unit,one_mul,fusionFPDim_iso ℂ a]
    rw [eq,Fibonacci.tau_square]
  · exact (squaredNorm_pair ℂ i j (s i) (u j) w).trans (by rw [sq])
  change categoricalDimOfIso ℂ w ^ 2 / squaredNormOfIso ℂ (w (pairClasses ℂ C F (i,j))) = _
  rw [categoricalDim_deligne ℂ s u w,mul_pow,tau_factor,
    squaredNorm_pair ℂ i j (s i) (u j) w,sq,mul_div_mul_comm]
  have nz : φ ^ 2 ≠ 0 := fun h => tau_nonintegral (n := 1) (by decide) 0 (by simp [h])
  rw [mul_div_cancel_right₀ _ nz,mul_comm]

end CatLib.Frobenius.DeligneExchange
