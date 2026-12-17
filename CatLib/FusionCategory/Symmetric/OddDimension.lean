/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:09:26 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.FusionCategory.Symmetric.ParityGrading
public import CatLib.TensorCategory.Crossed.Faithful

/-! # The neutral component of a sign grading

A nontrivial grading by the signs is faithful and has two components of equal
Frobenius–Perron dimension. For an integral fusion category the dimension of the
neutral component is an integer. Applying this to the parity of a positive
symmetry gives the Tannakian criterion of EGNO 9.9.32 over ℂ.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

/-- Every nontrivial sign grading has a neutral fusion subcategory of index two. -/
theorem FusionGrading.neutral_eq_top_or_twice_fpDim (γ : FusionGrading k C ℤˣ) :
    γ.neutralClasses = ⊤ ∨ fusionGlobalFPDim (C := C) k = 2 * γ.neutralClasses.fpDim := by
  by_cases h : ∀ i, γ.degree i = 1
  · exact Or.inl (top_unique (fun i _ => h i))
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hf : γ.IsFaithful := by
      intro g
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact ⟨_, γ.degree_unit⟩
      · exact ⟨j, (Int.units_eq_one_or (γ.degree j)).resolve_left hj⟩
    exact Or.inr (by simpa only [Fintype.card_units_int, Nat.cast_ofNat] using γ.faithful_iff_fpDim.mp hf)

/-- The dimension of a fusion subcategory of an integral fusion category is an integer. -/
theorem ClosedSimpleClasses.exists_int_fpDim_of_integral (S : ClosedSimpleClasses k C)
    (integral : IsIntegralFusion (C := C) k) : ∃ z : ℤ, S.fpDim = z := by
  classical
  choose d hd using fun i : SimpleClass C => integral i.rep
  refine ⟨∑ i ∈ Finset.univ.filter S.mem, (d i)^2, ?_⟩
  simp only [S.fpDim_eq_sum, hd, Int.cast_sum, Int.cast_pow]

/-- An integral fusion category of odd dimension admits no nontrivial sign grading. -/
theorem FusionGrading.neutral_eq_top_of_odd_fpDim (γ : FusionGrading k C ℤˣ)
    (integral : IsIntegralFusion (C := C) k) {n : ℕ}
    (dim : fusionGlobalFPDim (C := C) k = n) (odd : Odd n) : γ.neutralClasses = ⊤ := by
  rcases γ.neutral_eq_top_or_twice_fpDim with all | twice
  · exact all
  obtain ⟨z, hz⟩ := γ.neutralClasses.exists_int_fpDim_of_integral integral
  rw [dim, hz] at twice
  have eq : (n : ℤ) = 2 * z := by exact_mod_cast twice
  obtain ⟨m, hm⟩ := odd
  omega

/-- A complex symmetric fusion category of odd Frobenius–Perron dimension is Tannakian. -/
theorem isTannakian_of_odd_fpDim {C : Type*} [Category* C] [FusionCategory ℂ C]
    [SymmetricCategory C] {n : ℕ} (dim : fusionGlobalFPDim (C := C) ℂ = n)
    (odd : Odd n) : IsTannakian ℂ C := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨p, hp⟩ := exists_positive_symmetry C
  have all := (p.grading ℂ).neutral_eq_top_of_odd_fpDim integral_of_symmetric dim odd
  apply IsPositiveSymmetric.isTannakian
  intro i
  have hi : (p.grading ℂ).neutralClasses.mem i := by rw [all]; trivial
  have eq := p.signed_dimension hp (((p.grading ℂ).component_simple_rep 1 i).mpr hi)
  simpa using eq

end CatLib
