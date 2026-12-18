/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:57:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScalarDivisibility

/-! # Integral trace relations for adjoint orbits

The trace on U has coordinates indexed by the actors. Evaluating this
integer vector on the signed dimension character gives the mass of U.
Integer linear combinations of fusion rows can therefore certify the
whole mass even if they do not isolate the individual simple labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory FusionCenter IntrinsicSphericalization BalancedCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "d" => simpleDimension C
local notation "M" => signedCoefficient C
local notation "I" => SimpleClass C
local notation "δ" => fusionDualClass (C := C) ℂ

/-- Evaluation on the intrinsic dimension character. -/
def evaluate : (I → ℤ) →ₗ[ℤ] ℂ where
  toFun r := ∑ a, (r a : ℂ) * d a
  map_add' r s := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' m r := by simp [zsmul_eq_mul,Finset.mul_sum,mul_assoc]

theorem evaluate_single (a : I) : evaluate C (Pi.single a 1) = d a := by
  simp [evaluate,Pi.single_apply,ite_mul]

theorem evaluate_product (a b : I) : evaluate C (M a b) = d a * d b :=
  (simpleDimension_product C a b).symm

/-- The trace of each signed fusion matrix restricted to the indicated labels.
It makes sense for a set not preserved by all the matrices. -/
def traceVector (U : Set I) : I → ℤ :=
  ∑ i ∈ Finset.univ.filter (· ∈ U), fun a => M a i i

theorem evaluate_trace (U : Set I) : evaluate C (traceVector C U) = mass d U := by
  rw [traceVector,map_sum]
  exact Finset.sum_congr rfl fun i _ => sum_diagonal C i

theorem evaluate_subcategory (S : ClosedSimpleClasses ℂ C) :
    evaluate C (traceVector C {a | S.mem a}) = S.categoricalDim := by
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [evaluate_trace,S.categoricalDim_eq_sum s,mass]
  simp_rw [norm_eq C s]
  exact Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter S.mem ↔ S.mem i)
    (fun i => d i ^ 2)

/-- Relations obtained without division in the signed ring. The last two
families account for the duality and commutativity of the character. -/
def relations (V : Set I) : Submodule ℤ (I → ℤ) :=
  Submodule.span ℤ {r |
    (∃ i ∉ V, r = Pi.single i 1) ∨
    (∃ i ∉ V, ∃ a, r = M a i) ∨
    (∃ i, r = Pi.single i 1 - Pi.single (δ i) 1) ∨
    (∃ a b, r = M a b - M b a)}

theorem evaluate_relation (x : I) {r : I → ℤ} (hr : r ∈ relations C (bad C x)) :
    IsIntegral ℤ (evaluate C r / d x) := by
  unfold relations at hr
  induction hr using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨i,hi,rfl⟩ | ⟨i,hi,a,rfl⟩ | ⟨i,rfl⟩ | ⟨a,b,rfl⟩
    · rw [evaluate_single]
      exact not_not.mp hi
    · rw [evaluate_product,mul_div_assoc]
      exact (dim_integral C a).mul (not_not.mp hi)
    · rw [map_sub,evaluate_single,evaluate_single,simpleDimension_dual,sub_self,zero_div]
      exact isIntegral_zero
    · rw [map_sub,evaluate_product,evaluate_product,mul_comm,sub_self,zero_div]
      exact isIntegral_zero
  | zero => rw [map_zero,zero_div]; exact isIntegral_zero
  | add _ _ _ _ a b => rw [map_add,add_div]; exact a.add b
  | smul m _ _ a =>
    rw [map_smul,zsmul_eq_mul,mul_div_assoc]
    exact (isIntegral_intCast m).mul a

theorem of_orbit_trace (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I) (n : ℕ) (y : I)
    (h : traceVector C (piece C n y) ∈ relations C (bad C x)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / d x) := by
  obtain ⟨m,e⟩ := global_eq C s n y
  have g := evaluate_relation C x h
  rw [evaluate_trace] at g
  rw [e,mul_div_assoc]
  exact (isIntegral_natCast m).mul g

attribute [local instance] ClosedSimpleClasses.fusionCategory

theorem of_subcategory_trace (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (S : ClosedSimpleClasses ℂ C)
    (h : traceVector C {i | S.mem i} ∈ relations C (bad C x)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / d x) := by
  let := SimpleClass.fintype ℂ S.Category
  have nz : S.categoricalDim ≠ 0 := by
    rw [S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
    exact categoricalDimOfIso_ne_zero ℂ _
  have g := evaluate_relation C x h
  rw [evaluate_subcategory] at g
  simpa only [div_mul_div_cancel₀ nz] using (S.globalIndex_isIntegral s).mul g

end CatLib.Frobenius.Tower
