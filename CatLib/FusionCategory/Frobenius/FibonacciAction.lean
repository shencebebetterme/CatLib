/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:36:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FibonacciLoop
public import CatLib.FusionCategory.Frobenius.QuadraticOrbit

/-! # The exact Fibonacci fusion rule and its action on every simple -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Tower IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
variable {t : ℂ} {x y : SimpleClass C}
open Finset
local notation "f" => Perron.f
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "M" => simpleFusionMatrix ℂ
variable {a : SimpleClass C}

omit [Fintype (SimpleClass C)] in
theorem FibonacciLoop.dual (h : FibonacciLoop a) : fusionDualClass ℂ a = a := by
  let := simple_rightDual ℂ a.rep
  change SimpleClass.of (a.repᘁ : C) = a
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨h.self.some.symm⟩

theorem FibonacciLoop.matrix (h : FibonacciLoop a) : M a * M a = 1 + M a := by
  have unit : f (u) = 1 := by rw [Perron.f,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  have ne : a ≠ (u) := by
    intro e
    have t := h.fp
    rw [e,unit] at t
    norm_num at t
  have one : N a.rep a.rep (u).rep = 1 := by
    have r := fusionMultiplicity_unit ℂ a a
    rw [h.dual,ite_eq_left rfl] at r
    exact_mod_cast r
  let S := (univ.erase (u)).erase a
  have r := Perron.row a a
  rw [← sq,h.fp,← add_sum_erase _ _ (mem_univ (u)),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨ne,mem_univ a⟩),
    show Perron.N a a (u) = 1 by simp [Perron.N,one],unit,one_mul,add_right_inj] at r
  have nn (j : I) (_ : j ∈ S) : 0 ≤ Perron.N a a j * f j :=
    mul_nonneg (Perron.nonneg ..) (Perron.pos j).le
  have big : 1 ≤ Perron.N a a a := by
    unfold Perron.N
    exact_mod_cast Nat.pos_of_ne_zero h.hit
  have aa : Perron.N a a a = 1 := by
    apply le_antisymm _ big
    apply (mul_le_mul_iff_left₀ (Perron.pos a)).mp
    rw [one_mul]
    exact (le_add_of_nonneg_right (sum_nonneg nn)).trans_eq r
  have zero : ∀ j ∈ S, Perron.N a a j * f j = 0 := by
    rw [aa,one_mul,add_eq_left] at r
    exact (sum_eq_zero_iff_of_nonneg nn).mp r
  have self : N a.rep a.rep a.rep = 1 := by unfold Perron.N at aa; exact_mod_cast aa
  rw [simpleFusionMatrix_mul,← add_sum_erase _ _ (mem_univ (u)),one,Nat.cast_one,one_smul,
    simpleFusionMatrix_unit,← add_sum_erase _ _ (mem_erase.mpr ⟨ne,mem_univ a⟩),
    self,Nat.cast_one,one_smul]
  suffices e : ∑ j ∈ S, (N a.rep a.rep j.rep : ℤ) • M j = 0 by rw [e,add_zero]
  apply sum_eq_zero
  intro j hj
  have z := (mul_eq_zero.mp (zero j hj)).resolve_right (Perron.pos j).ne'
  have nz : N a.rep a.rep j.rep = 0 := Nat.cast_eq_zero.mp z
  rw [nz,Nat.cast_zero,zero_smul]

theorem FibonacciLoop.column (h : FibonacciLoop a) (x : I) :
    ∑ j ∈ univ.erase x, (M a j x)^2 = 1 := by
  have sym := simpleFusionMatrix_dual ℂ a
  rw [h.dual] at sym
  have e := congrArg (fun A : Matrix I I ℤ => A x x) h.matrix
  change (M a * M a) x x = (1 + M a) x x at e
  rw [Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply_eq] at e
  have t (j : I) : M a x j * M a j x = (M a j x)^2 := by
    have b : M a x j = M a j x := congrArg (fun A : Matrix I I ℤ => A x j) sym
    rw [b,sq]
  simp_rw [t] at e
  rw [← add_sum_erase _ _ (mem_univ x)] at e
  have nn : 0 ≤ ∑ j ∈ univ.erase x, (M a j x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have pos : 0 ≤ M a x x := Int.natCast_nonneg (N a.rep x.rep x.rep)
  have lt : M a x x < 2 := by by_contra! high; nlinarith
  have cases : M a x x = 0 ∨ M a x x = 1 := by omega
  rcases cases with c|c <;> rw [c] at e <;> linarith

end CatLib.Frobenius.DeligneExchange
