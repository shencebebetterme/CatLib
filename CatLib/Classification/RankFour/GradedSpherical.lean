/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:05:41 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.Classification.RankFour.GradedFibonacci
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.FusionCategory.Sphericalization.WeaklyIntegral

/-! # Sphericality of self-dual rank-four categories with a nontrivial grading -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- If the only simple dimensions are one and a common value strictly below two,
all products are multiplicity-free. An invertible output has multiplicity at most
one by tensor duality; the Perron character bounds all the other outputs. -/
theorem multiplicityFree_of_two_small_dimensions (sd : SelfDualSimples C)
    (φ : ℝ) (lower : 1 < φ) (upper : φ < 2)
    (vals : ∀ i : SimpleClass C,
      let d := (fusionBasedRingData (C := C) ℂ).fpDim ((fusionBasedRingData ℂ).basis i)
      d = 1 ∨ d = φ) (i j l : SimpleClass C) :
    fusionMultiplicity ℂ i.rep j.rep l.rep ≤ 1 := by
  classical
  let B := fusionBasedRingData (C := C) ℂ
  let un := (fusionBasedRingData_isFusion (C := C) ℂ).2
  let D := B.fpDimRingHom un (B.isTransitive_of_unital un)
  let d (q : SimpleClass C) := D (B.basis q)
  have positive (q : SimpleClass C) : 0 < d q := B.fpDim_basis_pos un (B.isTransitive_of_unital un) q
  rcases vals l with one | high
  · have h := invertible_of_dimension_one l one
    let := h.isEquivalence_tensorRight
    let V := i.rep ⊗ l.rep
    let : Simple V := simple_obj (tensorRight l.rep) i.rep
    rw [SelfDualSphericalization.fusionMultiplicity_swap_last _ _ _ (sd i).some]
    change Module.finrank ℂ (j.rep ⟶ V) ≤ 1
    rw [(Linear.homCongr ℂ (Iso.refl j.rep) (SimpleClass.repOfIso V).symm).finrank_eq,
      simpleClass_hom_finrank]
    split <;> decide
  · let n (q : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep q.rep
    have prod : d i * d j = ∑ q, (n q : ℝ) * d q := by
      change D (B.basis i) * D (B.basis j) = _
      rw [← map_mul,← B.sum_coeff_smul,map_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [zsmul_eq_mul,map_mul,map_intCast]
      change ((fusionClassBasis ℂ).repr ((fusionClassBasis ℂ) i * (fusionClassBasis ℂ) j) q : ℝ) * _ = _
      rw [fusionClassBasis_mul_coeff,Int.cast_natCast]
    have small (q : SimpleClass C) : d q ≤ φ := by
      rcases (show d q = 1 ∨ d q = φ from vals q) with e | e
      · exact e.symm ▸ lower.le
      · exact e.le
    have term : (n l : ℝ) * d l ≤ d i * d j := by
      rw [prod]
      exact Finset.single_le_sum (fun q _ => mul_nonneg (Nat.cast_nonneg _) (positive q).le) (Finset.mem_univ l)
    have lt : (n l : ℝ) ≤ φ := by
      change d l = φ at high
      rw [high] at term
      exact le_of_mul_le_mul_right (term.trans (mul_le_mul (small i) (small j) (positive j).le (by linarith)))
        (by linarith)
    have : n l < 2 := by exact_mod_cast lt.trans_lt upper
    exact Nat.le_of_lt_succ this

/-- Every self-dual complex rank-four fusion category admitting a nontrivial
finite faithful group grading is spherical. -/
theorem spherical_of_nontrivial_grading (sd : SelfDualSimples C)
    (hr : Fintype.card (SimpleClass C) = 4) {G : Type*} [Group G] [Fintype G] [Nontrivial G]
    (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful) : AdmitsSphericalStructure C := by
  by_cases hw : IsWeaklyIntegralFusion (C := C) ℂ
  · exact SelfDualSphericalization.spherical_of_weaklyIntegral sd hw
  obtain ⟨φ,low,high,vals⟩ := (graded_fibonacci_dimensions γ hf hr hw).2
  obtain ⟨e,hu,_⟩ := category_number_duality (C := C) ℂ hr
  exact spherical_of_selfDual_multiplicityFree sd e hu (fun i j l =>
    multiplicityFree_of_two_small_dimensions sd φ low high vals (e i) (e j) (e l))

end CatLib.RankFour

