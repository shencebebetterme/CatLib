/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:22:05 +08:00
-/
module

public import CatLib.Models.SlTwo.Adjoint
public import CatLib.Models.SlTwo.FundamentalPhase
public import CatLib.FusionCategory.Fibonacci.GaloisOrbit
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Recognition of the adjoint level-three model by its Fibonacci square -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits BraidedCategory
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open ChannelComparison
attribute [local instance] Abelian.hasFiniteBiproducts

namespace Fibonacci.Split
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

def numbering (a : SimpleClass C) (ne : fusionUnitClass ℂ ≠ a)
    (all : ∀ i : SimpleClass C, i ≠ a → i = fusionUnitClass ℂ) :
    Labels (obj a.rep) where
  index := {
    toFun := fun i => if i then a else fusionUnitClass ℂ
    invFun := fun i => decide (i = a)
    left_inv := by intro i; cases i <;> simp [ne]
    right_inv := by
      intro i
      by_cases e : i = a
      · simp [e]
      · simp [e, (all i e).symm] }
  iso i := by
    cases i
    · exact (fusionUnitClassRepIso ℂ).symm
    · exact Iso.refl _

theorem from_table (e : Fin 2 ≃ SimpleClass C) (u : e 0 = fusionUnitClass ℂ)
    (m : ∀ i, categoryTable ℂ e 1 1 i = 1) :
    Nonempty (Labels (obj (e 1).rep)) ∧ fusionFPDim ℂ (e 1).rep = φ ∧
      Nonempty (Split (e 1).rep) := by
  let := Fintype.ofEquiv _ e
  have d := fusionFPDim_sum_simples ℂ ((e 1).rep ⊗ (e 1).rep)
  rw [fusionFPDim_tensor,← e.sum_comp,Fin.sum_univ_two] at d
  have eq : fusionFPDim ℂ (e 1).rep ^ 2 = 1 + fusionFPDim ℂ (e 1).rep := by
    change _ = (categoryTable ℂ e 1 1 0 : ℝ) * _ + (categoryTable ℂ e 1 1 1 : ℝ) * _ at d
    rw [m,m,u,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at d
    simpa [pow_two] using d
  have dim : fusionFPDim ℂ (e 1).rep = φ := by
    have factor : (fusionFPDim ℂ (e 1).rep - φ) * (fusionFPDim ℂ (e 1).rep * φ + 1) = 0 := by
      linear_combination φ * eq - fusionFPDim ℂ (e 1).rep * Real.goldenRatio_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right
      (add_pos (mul_pos (fusionFPDim_rep_pos ℂ (e 1)) Real.goldenRatio_pos) one_pos).ne')
  have ne : fusionUnitClass ℂ ≠ e 1 := u ▸ e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have all : ∀ i, i ≠ e 1 → i = fusionUnitClass ℂ := by
    intro i h
    obtain ⟨i,rfl⟩ := e.surjective i
    fin_cases i
    · exact u
    · exact (h rfl).elim
  refine ⟨⟨numbering _ ne all⟩,dim,?_⟩
  have sd : e 1 = fusionDualClass ℂ (e 1) := by
    have h := fusionMultiplicity_unit ℂ (e 1) (e 1)
    rw [← u] at h
    change (categoryTable ℂ e 1 1 0 : ℤ) = _ at h
    rw [m] at h
    split at h
    · assumption
    · norm_num at h
  let := simple_rightDual ℂ (e 1).rep
  obtain ⟨iso⟩ : Nonempty (((e 1).repᘁ : C) ≅ (e 1).rep) :=
    SimpleClass.of_eq_iff.mp (sd.symm.trans (SimpleClass.of_rep _).symm)
  obtain ⟨sq⟩ := fibonacci_tensor_square ℂ iso dim (by
    intro i inv
    apply all
    rintro rfl
    exact Real.one_lt_goldenRatio.ne ((fusionFPDim_rep_of_invertible ℂ _ inv).symm.trans dim))
  exact ⟨ofIso sq⟩

/-- A linear braided equivalence to a specified scalar conjugate. -/
def ConjugateBy (σ : ℂ ≃ₐ[ℚ] ℂ) (C D : Type*) [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D] : Prop :=
  letI := FusionCategory.conjugate (C := D) σ.toRingEquiv; Nonempty (LinearBraidedEquivalence ℂ C D)

end Fibonacci.Split

namespace SlTwo.SU2

/-- The adjoint A₁ model at shifted level five, with Galois-conjugate
complex scalar action. The braiding is restricted from the Racah model. -/
def EquivalentAtFive (C : Type*) [Category* C] [FusionCategory ℂ C] [BraidedCategory C] : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPrimitiveRoot (σ (qPhase 3 1) ^ 2) 5 ∧
    Fibonacci.Split.ConjugateBy σ C (EvenPart 3)

theorem parameter_at_five (σ : ℂ ≃ₐ[ℚ] ℂ) : IsPrimitiveRoot (σ (qPhase 3 1) ^ 2) 5 := by
  have eq : qPhase 3 1 ^ 2 = Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) := by
    rw [sq,← qPhase_add,qPhase]
    push_cast
    congr 1
    ring
  rw [← map_pow,eq]
  exact (Complex.isPrimitiveRoot_exp 5 (by decide)).map_of_injective σ.injective

theorem even_three_square : ∀ i, categoryTable ℂ (evenLabels 3) 1 1 i = 1 := by
  rw [even_categoryTable]
  decide

theorem equivalentAtFive_of_fibonacci {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    [BraidedCategory C] {A : C} [Simple A] (v : Labels (Fibonacci.Split.obj A))
    (d : fusionFPDim ℂ A = φ) (S : Fibonacci.Split A) : EquivalentAtFive C := by
  obtain ⟨⟨w⟩,d',⟨T⟩⟩ := Fibonacci.Split.from_table (evenLabels 3) (evenLabels_zero 3) even_three_square
  obtain ⟨σ,t⟩ := Fibonacci.Split.galois_equivalence v w d d' S T
  exact ⟨σ,parameter_at_five σ,t⟩

end SlTwo.SU2

end CatLib
