/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:17:43 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.BraidedForm
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Braided Fibonacci categories form a single Galois orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Split
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits BraidedCategory
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open ChannelComparison Polynomial
variable {C D : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]

theorem Admits.conjugate {A : C} {z : ℂ} (h : Admits A z) (σ : ℂ ≃+* ℂ) :
    letI := FusionCategory.conjugate (C := C) σ
    Admits A (σ z) := by
  obtain ⟨B,f,r⟩ := h
  refine ⟨B,?_,?_⟩
  · intro i j l b a
    refine (f i j l b a).trans ?_
    apply Finset.sum_congr rfl
    intro c _
    have e : σ.symm (entries (-((σ z)^2+1)/σ z) i j l b a c) =
        entries (-(z^2+1)/z) i j l b a c := by
      simp [entries,apply_ite σ.symm]
    exact congrArg (fun t : ℂ => t • (B.inc c l b ≫ B.inc i j c ▷ obj A l)) e.symm
  · intro i j a
    refine (r i j a).trans ?_
    have e : σ.symm (crossings (σ z) i j a) = crossings z i j a := by
      simp [crossings,apply_ite σ.symm]
    exact congrArg (fun t : ℂ => t • B.inc j i a) e.symm

theorem primitive_conjugate {x y : ℂ} (p : IsPrimitiveRoot (-x) 5) (q : IsPrimitiveRoot (-y) 5) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = y := by
  obtain ⟨σ,e⟩ := exists_complex_lift_of_minpoly_root (p.isIntegral (by decide))
    (show aeval (-y) (minpoly ℤ (-x)) = 0 by
      rw [← cyclotomic_eq_minpoly p (by decide),cyclotomic_eq_minpoly q (by decide)]
      exact minpoly.aeval ..)
  exact ⟨σ,by simpa using e⟩

/-- Conjugation changes the complex scalar action, retaining the original
tensor product and braiding. The equivalence after this change is linear. -/
theorem galois_equivalence {A : C} {B : D} [Simple A] [Simple B]
    (v : Labels (obj A)) (w : Labels (obj B))
    (d : fusionFPDim ℂ A = φ) (d' : fusionFPDim ℂ B = φ)
    (S : Split A) (T : Split B) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := D) σ.toRingEquiv; Nonempty (LinearBraidedEquivalence ℂ C D) := by
  obtain ⟨x,p,P,h,k⟩ := normal_form d S
  obtain ⟨y,q,g⟩ := normal_form d' T
  obtain ⟨σ,e⟩ := primitive_conjugate q p
  refine ⟨σ,?_⟩
  have t := g.conjugate σ.toRingEquiv
  change σ.toRingEquiv y = x at e
  rw [e] at t
  obtain ⟨Q,h',k'⟩ := t
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  exact P.recognition Q v w false (Iso.refl _) (Iso.refl _) h h' k k'

end CatLib.Fibonacci.Split
