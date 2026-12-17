/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:50:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalAdjointGrading
public import CatLib.TensorCategory.Crossed.Faithful
public import Mathlib.GroupTheory.Index

/-! # The adjoint quotient and the kernel of a faithful grading (§9.1) -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {C : Type u} [Category* C] [FusionCategory ℂ C]

attribute [local instance] FusionGrading.neutralFusionCategory
variable [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading ℂ C G)

/-- The neutral component of any faithful grading has dimension equal
to that of the adjoint part times the cardinality of the actual kernel
of the universal surjection. This holds for both notions of dimension. -/
theorem grading_index (hf : γ.IsFaithful) :
    ∃ π : fusionUniversalGradingGroup ℂ C →* G, Function.Surjective π ∧
      (∀ i, π ((fusionUniversalGrading ℂ C).degree i) = γ.degree i) ∧
      γ.neutralClasses.categoricalDim = Nat.card π.ker * (ambientAdjoint C).categoricalDim ∧
      γ.neutralClasses.fpDim = Nat.card π.ker * (ambientAdjoint C).fpDim := by
  obtain ⟨π,hπ,_⟩ := fusionUniversalGrading_lift ℂ C γ
  have onto : Function.Surjective π := by
    intro g
    obtain ⟨i,hi⟩ := hf g
    exact ⟨_,(hπ i).trans hi⟩
  let U := fusionUniversalGradingGroup ℂ C
  let δ := fusionUniversalGrading ℂ C
  let := fusionUniversalGradingGroup_finite ℂ C
  let := Fintype.ofFinite U
  let : Finite G := Finite.of_surjective π onto
  let := Fintype.ofFinite G
  have card : Fintype.card U = Fintype.card G * Nat.card π.ker := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,mul_comm]
    exact (Subgroup.card_ker_mul_card_of_surjective onto).symm
  have all : δ.IsFaithful := fusionUniversalGrading_faithful ℂ C
  refine ⟨π,onto,hπ,?_,?_⟩
  · let := SimpleClass.fintype ℂ (γ.Component 1)
    let := SimpleClass.fintype ℂ (δ.Component 1)
    let s := simpleDoubleDualIso (C := C) ℂ
    let t := simpleDoubleDualIso (C := γ.Component 1) ℂ
    let v := simpleDoubleDualIso (C := δ.Component 1) ℂ
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card G : ℂ) ≠ 0)
    rw [ambientAdjoint_eq_neutral,neutral_categoricalDim γ t,neutral_categoricalDim δ v,
      ← γ.categoricalDim_complex hf s t,δ.categoricalDim_complex all s v,card,Nat.cast_mul,mul_assoc]
  · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card G : ℝ) ≠ 0)
    rw [ambientAdjoint_eq_neutral,← γ.faithful_iff_fpDim.mp hf,δ.faithful_iff_fpDim.mp all,
      card,Nat.cast_mul,mul_assoc]

/-- Proposition 9.1 implies divisibility by the neutral dimension of every
faithful grading, without a new diagonal-power argument. -/
theorem neutral_of_adjoint (hf : γ.IsFaithful) (X : C) [Simple X]
    (h : SubcategoryDivisibility (ambientAdjoint C) X) :
    SubcategoryDivisibility γ.neutralClasses X := by
  obtain ⟨π,_,_,dim,fp⟩ := grading_index γ hf
  constructor
  · rw [dim,mul_div_assoc]
    exact (isIntegral_natCast _).mul h.1
  · intro pu
    rw [fp,mul_div_assoc]
    exact (isIntegral_natCast _).mul (h.2 pu)

/-- In the reverse direction it suffices to test the universal grading.
Its group lives in the universe of the simple labels. -/
theorem adjoint_iff_all_gradings (X : C) [Simple X] :
    SubcategoryDivisibility (ambientAdjoint C) X ↔
    ∀ (H : Type u) [Group H] (δ : FusionGrading ℂ C H), δ.IsFaithful →
      SubcategoryDivisibility δ.neutralClasses X := by
  constructor
  · exact fun h _ _ δ hf => neutral_of_adjoint δ hf X h
  · intro h
    rw [ambientAdjoint_eq_neutral]
    exact h _ (fusionUniversalGrading ℂ C) (fusionUniversalGrading_faithful ℂ C)

end CatLib.Frobenius.LocalChain
