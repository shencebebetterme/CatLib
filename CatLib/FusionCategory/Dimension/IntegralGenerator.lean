/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:47:45 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntegralSubcategory

/-!
# Integral generators of weakly integral fusion categories

In any rank above one there is a nonunit simple with integral FP dimension.
Indeed, a product with the dual belongs to the integral subcategory, and
its only possible constituent in the trivial subcategory is one copy of the
tensor unit. In that case the original simple already has dimension one.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]

/-- Every nontrivial weakly integral fusion category has a nontrivial integral simple. -/
theorem IsWeaklyIntegralFusion.exists_integral_nonunit
    (h : IsWeaklyIntegralFusion (C := C) k) (rank : 1 < Fintype.card (SimpleClass C)) :
    ∃ i, i ≠ fusionUnitClass k ∧ (integralClasses k C).mem i := by
  let u := fusionUnitClass (C := C) k
  let := Fintype.one_lt_card_iff_nontrivial.mp rank
  obtain ⟨i,hi⟩ := exists_ne u
  let j := fusionDualClass k i
  have ad : adjointSubcategory ⊤ (i.rep ⊗ j.rep) :=
    fun _ _ _ gen => gen _ ⟨i.rep,trivial,inferInstance,⟨Iso.refl _ ⊗ᵢ fusionDualClassRepIso k i⟩⟩
  have sub := h.adjoint_le_integral k _ ad
  by_contra! out
  have one : fusionMultiplicity k i.rep j.rep u.rep = 1 := by
    have z := fusionMultiplicity_unit k i (fusionDualClass k i)
    rw [fusionDualClass_involutive k,ite_eq_left rfl] at z
    exact_mod_cast z
  have sqr : fusionFPDim k i.rep ^ 2 = 1 := by
    rw [sq,← show fusionFPDim k (i.rep ⊗ j.rep) = fusionFPDim k i.rep * fusionFPDim k i.rep by
      rw [fusionFPDim_tensor,fusionFPDim_iso k (fusionDualClassRepIso k i),fusionFPDim_dual_rep],
      fusionFPDim_sum_simples,Finset.sum_eq_single u]
    · change (fusionMultiplicity k i.rep j.rep u.rep : ℝ) * fusionFPDim k u.rep = 1
      rw [one,fusionFPDim_iso k (fusionUnitClassRepIso k),fusionFPDim_unit,Nat.cast_one,one_mul]
    · intro a _ ha
      have zero : Module.finrank k (a.rep ⟶ i.rep ⊗ j.rep) = 0 := by
        by_contra nz
        exact out a ha (sub a (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)))
      simp [zero]
    · simp
  exact out i hi ⟨1,by rw [Int.cast_one]; nlinarith [fusionFPDim_rep_pos k i]⟩

/-- Irrational dimensions off the unit obstruct weak integrality. -/
theorem not_weaklyIntegral_of_irrational_nonunits (rank : 1 < Fintype.card (SimpleClass C))
    (irr : ∀ i, i ≠ fusionUnitClass (C := C) k → Irrational (fusionFPDim k i.rep)) :
    ¬ IsWeaklyIntegralFusion (C := C) k := by
  intro h
  obtain ⟨i,hi,n,e⟩ := h.exists_integral_nonunit k rank
  exact irr i hi ⟨n,by rw [Rat.cast_intCast,e]⟩

end CatLib
