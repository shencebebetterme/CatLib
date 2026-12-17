/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.IndicatorSpherical

/-! # Total reality of spherical dimensions

Every conjugate of a spherical dimension is real. In particular the
normalized squared dimensions of the simple objects of the center remain
nonnegative under each automorphism of the complex numbers.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib CatLib.FusionCenter
open scoped ComplexConjugate

namespace CatLib

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Frobenius reciprocity identifies the dual character with the complex
conjugate on every one-dimensional character of the fusion ring. -/
theorem fusionCharacter_dual_conj (d : SimpleClass C → ℂ)
    (unital : d (fusionUnitClass ℂ) = 1)
    (mult : ∀ i j, d i * d j = ∑ t, (fusionMultiplicity ℂ i.rep j.rep t.rep : ℂ) * d t)
    (i : SimpleClass C) : d (fusionDualClass ℂ i) = conj (d i) := by
  let N (a b c : SimpleClass C) := fusionMultiplicity ℂ a.rep b.rep c.rep
  have tr (j t : SimpleClass C) : N (fusionDualClass ℂ i) j t = N i t j := by
    have h := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℤ => M t j)
      (simpleFusionMatrix_dual ℂ i)
    exact Int.natCast_inj.mp h
  have ch (j t : SimpleClass C) : d j * d t = ∑ z, (N j t z : ℂ) * d z := mult j t
  let s := ∑ j, d j * conj (d j)
  have pos : 0 < ∑ j, Complex.normSq (d j) := by
    apply Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    exact ⟨fusionUnitClass ℂ, Finset.mem_univ _, by simp [unital]⟩
  have hs : s ≠ 0 := by
    dsimp only [s]
    simp_rw [Complex.mul_conj]
    exact_mod_cast pos.ne'
  apply mul_right_cancel₀ hs
  calc
    _ = ∑ j, (d (fusionDualClass ℂ i) * d j) * conj (d j) := by
      simp [s, Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ t, (N i t j : ℂ) * d t * conj (d j) := by
      simp_rw [ch, Finset.sum_mul, tr]
    _ = ∑ t, d t * conj (d i * d t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [ch, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_comm, mul_assoc]
    _ = _ := by simp [s, Finset.mul_sum, mul_left_comm]

/-- Every Galois conjugate of the spherical dimension of an arbitrary
object is fixed by complex conjugation. -/
theorem sphericalDimension_galois_real (p : PivotalStructure C) (h : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (X : C) :
    conj (σ (pivotalDimension ℂ p X)) = σ (pivotalDimension ℂ p X) := by
  let d (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  have hu : d (fusionUnitClass ℂ) = 1 :=
    (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have mult (i j : SimpleClass C) :
      d i * d j = ∑ l, (fusionMultiplicity ℂ i.rep j.rep l.rep : ℂ) * d l :=
    (pivotalDimension_tensor ℂ p i.rep j.rep).symm.trans (pivotalDimension_sum_simples ℂ p _)
  have real (i : SimpleClass C) : conj (σ (d i)) = σ (d i) := by
    have hm (i j : SimpleClass C) : σ (d i) * σ (d j) =
        ∑ l, (fusionMultiplicity ℂ i.rep j.rep l.rep : ℂ) * σ (d l) := by
      simpa using congrArg σ (mult i j)
    have hc := fusionCharacter_dual_conj (fun i => σ (d i)) (by simp [hu]) hm i
    have hd : d (fusionDualClass ℂ i) = d i :=
      (FusionCenter.pivotalDimension_dual_conj p i).trans (sphericalDimension_real p h i.rep)
    exact hc.symm.trans (congrArg σ hd)
  rw [pivotalDimension_sum_simples ℂ p X, map_sum, map_sum]
  change ∑ i, conj (σ ((Module.finrank ℂ (i.rep ⟶ X) : ℂ) * d i)) =
    ∑ i, σ ((Module.finrank ℂ (i.rep ⟶ X) : ℂ) * d i)
  simp only [map_mul, map_natCast, real]

/-- A spherical global dimension over the complex numbers is nonzero:
all its summands are squares of real numbers and the unit contributes one. -/
theorem sphericalGlobalDimension_ne_zero (p : PivotalStructure C) (h : p.IsSpherical) :
    (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) ≠ 0 := by
  have real (i : SimpleClass C) : ((pivotalDimension ℂ p i.rep).re : ℂ) = pivotalDimension ℂ p i.rep :=
    Complex.conj_eq_iff_re.mp (sphericalDimension_real p h i.rep)
  have pos : 0 < ∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep).re ^ 2 := by
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    have hu : pivotalDimension ℂ p (fusionUnitClass (C := C) ℂ).rep = 1 :=
      (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
    exact ⟨fusionUnitClass ℂ, Finset.mem_univ _, by simp [hu]⟩
  have eq : ((∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep).re ^ 2 : ℝ) : ℂ) =
      ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, real]
  rw [← eq]
  exact_mod_cast pos.ne'

/-- The normalized squared dimension used for the center measure stays
real and nonnegative under all complex field automorphisms. -/
theorem sphericalWeight_galois_nonnegative (p : PivotalStructure C) (h : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (X : C) :
    let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
    let w := σ ((pivotalDimension ℂ p X / D)^2)
    0 ≤ w.re ∧ w.im = 0 := by
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let z := σ (pivotalDimension ℂ p X / D)
  have hD : conj (σ D) = σ D := by
    simp only [D, map_sum, map_pow, sphericalDimension_galois_real p h σ]
  have rz : conj z = z := by
    simp only [z, map_div₀, hD, sphericalDimension_galois_real p h σ]
  change 0 ≤ (σ ((pivotalDimension ℂ p X / D)^2)).re ∧ _
  rw [map_pow]
  change 0 ≤ (z^2).re ∧ (z^2).im = 0
  rw [← Complex.conj_eq_iff_re.mp rz, ← Complex.ofReal_pow]
  exact ⟨sq_nonneg _, rfl⟩

end CatLib
