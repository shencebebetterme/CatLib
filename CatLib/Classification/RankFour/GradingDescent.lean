/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:41:27 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.FusionGradings
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionRing.Grading.GradedFPDimension

/-! # Singleton components of faithfully graded fusion categories

A neutral simple acts on a singleton component by a nonnegative integer
matrix of size one. Its Frobenius–Perron dimension is that integer. Equal
component dimensions imply weak integrality. In rank four the only
nontrivial grading left by this argument has component ranks two and two.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical
namespace CatLib

namespace BasedRingData
variable {ι A G : Type*} [Fintype ι] [Ring A] [Group G] [Fintype G]
  (B : BasedRingData ι A) (hu : B.IsUnital) (γ : B.toPositiveBasis.Grading G)

omit [Fintype G] in
include hu in
/-- A neutral basis vector acts by its integer FP dimension on every component of rank one. -/
theorem fpDim_neutral_of_singleton (x : ι) (single : ∀ y, γ.degree y = γ.degree x → y = x)
    (a : ι) (ha : γ.degree a = 1) :
    B.fpDim (B.basis a) = (B.coeff a x x : ℝ) := by
  let d (i : ι) := B.fpDim (B.basis i)
  let χ := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  have eq := χ.map_mul (B.basis a) (B.basis x)
  conv at eq => lhs; rw [← B.sum_coeff_smul a x, map_sum]
  have prod : ∑ i, (B.coeff a x i : ℝ) * d i = d a * d x := by
    simp only [zsmul_eq_mul, map_mul, map_intCast] at eq
    exact eq
  apply mul_right_cancel₀ (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) x).ne'
  change d a * d x = (B.coeff a x x : ℝ) * d x
  rw [← prod]
  apply Finset.sum_eq_single x
  · intro i _ hi
    have z : B.coeff a x i = 0 := by
      by_contra h
      exact hi (single i (by simpa [ha] using γ.mul_degree a x i h))
    simp [z]
  · simp

include hu in
/-- A faithful grading with a singleton component makes the whole ring weakly integral. -/
theorem weaklyIntegral_of_singleton_component (faith : γ.IsFaithful)
    (x : ι) (single : ∀ y, γ.degree y = γ.degree x → y = x) : B.IsWeaklyIntegral := by
  classical
  let n : ℤ := ∑ i, if γ.degree i = 1 then B.coeff i x x ^ 2 else 0
  have neutral : B.componentFPDim γ 1 = (n : ℝ) := by
    simp only [n, componentFPDim, Int.cast_sum, apply_ite, Int.cast_pow, Int.cast_zero]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : γ.degree a = 1
    · simp [h,B.fpDim_neutral_of_singleton hu γ x single a h]
    · simp [h]
  exact ⟨Fintype.card G * n, by rw [B.globalFPDim_eq_card_mul_neutral γ hu faith, neutral]; push_cast; rfl⟩

end BasedRingData

namespace RankFour

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {G : Type*} [Group G] [Fintype G] (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)

include hf in
theorem weaklyIntegral_of_singleton_component (x : SimpleClass C)
    (single : ∀ y, γ.degree y = γ.degree x → y = x) : IsWeaklyIntegralFusion (C := C) ℂ := by
  have h := (fusionBasedRingData (C := C) ℂ).weaklyIntegral_of_singleton_component
    (fusionBasedRingData_isFusion ℂ).2 γ hf x single
  obtain ⟨n,hn⟩ := h
  exact ⟨n,(fusionGlobalFPDim_eq_basedRing ℂ).trans hn⟩

include hf in
/-- A nontrivial faithful grading of a non-weakly-integral rank-four category
has two homogeneous components, each containing precisely two simples. -/
theorem grading_two_by_two [Nontrivial G] (hrank : Fintype.card (SimpleClass C) = 4)
    (hn : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Fintype.card G = 2 ∧ ∀ g : G, Nat.card {i // γ.degree i = g} = 2 := by
  classical
  let n (g : G) := Fintype.card {i // γ.degree i = g}
  have total : ∑ g, n g = 4 := by
    rw [← hrank, ← Fintype.card_congr (Equiv.sigmaFiberEquiv γ.degree), Fintype.card_sigma]
  have lower (g : G) : 2 ≤ n g := by
    by_contra! small
    obtain ⟨i,hi⟩ := hf g
    have card : Fintype.card {j // γ.degree j = g} = 1 := by
      have : Nonempty {j // γ.degree j = g} := ⟨i,hi⟩
      have pos := Fintype.card_pos (α := {j // γ.degree j = g})
      change Fintype.card {j // γ.degree j = g} < 2 at small
      omega
    have one : Subsingleton {j // γ.degree j = g} := Fintype.card_le_one_iff_subsingleton.mp card.le
    exact hn (weaklyIntegral_of_singleton_component γ hf i (fun j hj =>
      congrArg Subtype.val (one.elim (⟨j,hj.trans hi⟩ : {j // γ.degree j = g}) ⟨i,hi⟩)))
  have atMost : Fintype.card G * 2 ≤ 4 := by
    rw [← total]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (g := n) (fun a _ => lower a))
  have atLeast := Fintype.one_lt_card (α := G)
  have size : Fintype.card G = 2 := by omega
  refine ⟨size,fun g => ?_⟩
  have sat : (∑ _ : G, (2 : ℕ)) = ∑ a, n a := by simp [total,size]
  simpa [n, Nat.card_eq_fintype_card] using ((Finset.sum_eq_sum_iff_of_le fun a _ => lower a).mp sat g (Finset.mem_univ _)).symm

end RankFour
end CatLib
