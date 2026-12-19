/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:30:00 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.TensorRecognition
public import CatLib.FusionCategory.Fibonacci.GaloisOrbit
public import CatLib.NumberTheory.FixedIntegers

/-! # The two tensor forms of the Fibonacci fusion rule -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Split
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open ChannelComparison
variable {C D : Type*} [Category.{0} C] [FusionCategory ℂ C]
    [Category.{0} D] [FusionCategory ℂ D] {A : C} {B : D}

def TensorForm (A : C) (a : ℂ) : Prop :=
  ∃ P : ChannelComparison.Basis valid (obj A), P.Recouples (entries a)

theorem tensor_form [Simple A] (dim : fusionFPDim ℂ A = φ) (S : Split A) :
    ∃ a : ℂ, a ^ 2 + a = 1 ∧ TensorForm A a := by
  obtain ⟨d⟩ := S.data dim
  exact ⟨d.a,d.solve.2.2.2.1,d.scale.basis,d.recouples⟩

theorem TensorForm.conjugate {a : ℂ} (h : TensorForm A a) (σ : ℂ ≃+* ℂ) :
    let := FusionCategory.conjugate (C := C) σ
    TensorForm A (σ a) := by
  obtain ⟨P,f⟩ := h
  refine ⟨P,?_⟩
  intro i j l b y
  refine (f i j l b y).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  have e : σ.symm (entries (σ a) i j l b y c) = entries a i j l b y c := by
    simp [entries,apply_ite σ.symm]
  exact congrArg (fun t : ℂ => t • (P.inc c l b ≫ P.inc i j c ▷ obj A l)) e.symm

theorem root_exchange {b : ℂ} (q : b ^ 2 + b = 1) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ) ∧
      ∀ a : ℂ, a ^ 2 + a = 1 → a = b ∨ a = σ b := by
  have int : IsIntegral ℤ b := by
    refine ⟨Polynomial.X ^ 2 + (Polynomial.X - 1),Polynomial.monic_X_pow_add ?_,?_⟩
    · simpa only [← Polynomial.C_1, Polynomial.degree_X_sub_C] using
        (show (1 : WithBot ℕ) < (2 : ℕ) by decide)
    · rw [← Polynomial.aeval_def]
      simp only [map_add,map_sub,map_one,map_pow,Polynomial.aeval_X]
      linear_combination q
  have moves : ¬ ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ b = b := by
    intro fixed
    obtain ⟨n,rfl⟩ := integer_of_fixed_complex int fixed
    have h : n ^ 2 + n = 1 := by exact_mod_cast q
    have hn : n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ 1 ≤ n := by omega
    rcases hn with a|a|a|a <;> nlinarith
  obtain ⟨σ,ne⟩ := not_forall.mp moves
  have t : σ b ^ 2 + σ b = 1 := by simpa using congrArg σ q
  have v : σ b + b + 1 = 0 :=
    (mul_eq_zero.mp (show (σ b - b) * (σ b + b + 1) = 0 by linear_combination t - q)).resolve_left
      (sub_ne_zero.mpr ne)
  refine ⟨σ,?_,fun a h => ?_⟩
  · have s : (Real.sqrt 5 : ℂ)^2 = 5 := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    have w : (Real.sqrt 5 : ℂ) = 2*b+1 ∨ (Real.sqrt 5 : ℂ) = -(2*b+1) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination s - 4*q)
    rcases w with w|w <;> rw [w] <;> simp only [map_mul,map_ofNat,map_add,map_one,map_neg] <;>
      first | linear_combination 2*v | linear_combination -2*v
  · exact (mul_eq_zero.mp (show (a-b)*(a-σ b) = 0 by linear_combination h - q - (a-b)*v)).imp
      sub_eq_zero.mp sub_eq_zero.mp

def ConjugatePivot (p : PivotalStructure C) (q : PivotalStructure D) (σ : ℂ ≃ₐ[ℚ] ℂ) : Prop :=
  letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
  PivotallyEquivalent ℂ p q

theorem pivotal_forms [Subsingleton (PivotalStructure C)] (p : PivotalStructure C)
    (q : PivotalStructure D) (v : Labels (obj A)) (w : Labels (obj B))
    [Simple A] [Simple B] (d : fusionFPDim ℂ A = φ) (d' : fusionFPDim ℂ B = φ)
    (S : Split A) (T : Split B) :
    PivotallyEquivalent ℂ p q ∨
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ) ∧ ConjugatePivot p q σ := by
  obtain ⟨a,ha,P,r⟩ := S.tensor_form d
  obtain ⟨b,hb,u⟩ := T.tensor_form d'
  obtain ⟨σ,hσ,h⟩ := root_exchange hb
  rcases h a ha with e|e
  · obtain ⟨Q,s⟩ := u
    rw [e] at r
    obtain ⟨E,lin,⟨m⟩⟩ := P.tensorRecognition Q v w false (Iso.refl _) (Iso.refl _) r s
    exact .inl (pivotallyEquivalent_of_unique p q E lin)
  · refine .inr ⟨σ,hσ,?_⟩
    obtain ⟨Q,s⟩ := u.conjugate σ.toRingEquiv
    let := FusionCategory.conjugate (C := D) σ.toRingEquiv
    rw [e] at r
    obtain ⟨E,lin,⟨m⟩⟩ := P.tensorRecognition Q v w false (Iso.refl _) (Iso.refl _) r s
    exact pivotallyEquivalent_of_unique p q E lin

end CatLib.Fibonacci.Split
