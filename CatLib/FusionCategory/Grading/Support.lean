/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:21:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DegreeSupport
public import CatLib.FusionCategory.Grading.CategoricalDimension
public import CatLib.FusionCategory.Grading.NeutralDescentDimension
public import CatLib.FusionCategory.ImageEquivalence
public import CatLib.TensorCategory.Functor.Equivalence.Properties
public import CatLib.TensorCategory.Equivalence.GlobalDimension

/-! # Restricting a group grading to its support

The degrees that occur form a finite subgroup even if the initial grading
group is infinite. Both dimension formulas use the order of this subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
attribute [local instance] neutralFusionCategory

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

/-- The Frobenius–Perron index of the neutral component is the size of
the support. Faithfulness of the original grading is unnecessary. -/
theorem globalFPDim_eq_card_support_mul :
    fusionGlobalFPDim (C := C) k =
      Nat.card γ.support * fusionGlobalFPDim (C := γ.Component 1) k := by
  let := Fintype.ofFinite γ.support
  rw [Nat.card_eq_fintype_card, γ.globalFPDim_neutral_eq, ← γ.onSupport_neutral]
  exact γ.onSupport.faithful_iff_fpDim.mp γ.onSupport_faithful

/-- The same index formula for intrinsic dimension, independently of
any choice of pivotal structure. -/
theorem globalDim_eq_card_support_mul [NeZero (2 : k)] :
    globalDim k C = Nat.card γ.support * globalDim k (γ.Component 1) := by
  let := Fintype.ofFinite γ.support
  let s := simpleDoubleDualIso (C := C) k
  let t := simpleDoubleDualIso (C := γ.Component 1) k
  let u := simpleDoubleDualIso (C := γ.onSupport.Component 1) k
  rw [Nat.card_eq_fintype_card, FusionCategory.intrinsicDim_eq k C s,
    FusionCategory.intrinsicDim_eq k (γ.Component 1) t,
    γ.onSupport.categoricalDim_eq_card_mul_neutral γ.onSupport_faithful s u,
    ← γ.onSupport.componentNorm_one s u, ← γ.componentNorm_one s t]
  apply congrArg (_ * ·)
  unfold componentNorm
  exact Finset.sum_congr rfl fun i _ => by simp only [γ.onSupport_degree_eq_one]

/-- Identify the degree-one component by its essential image in the ambient
category. The functor and the component may live in different universes. -/
theorem tensorEquivalent_neutral {D : Type*} [Category* D] [FusionCategory k D]
    (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (image : ∀ X : C, F.essImage X ↔ γ.component k C 1 X) :
    IsTensorEquivalent k D (γ.Component 1) := by
  have h (X : C) : γ.neutralClasses.property X ↔ F.essImage X := (image X).symm
  let J := FusionImage.through k F γ.neutralClasses h
  let := FusionImage.throughEquivalence k F ff γ.neutralClasses h
  exact (isTensorEquivalent_iff k _ _).mpr
    ⟨J.asEquivalence, inferInstanceAs J.Monoidal, inferInstanceAs J.Additive,
      inferInstanceAs (J.Linear k)⟩

section Complex
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (γ : FusionGrading ℂ C G)

/-- The neutral component and ambient category reach the Perron bound under the same automorphisms. -/
theorem conjugate_dimension_iff_neutral (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ (globalDim ℂ C) = (fusionGlobalFPDim (C := C) ℂ : ℂ) ↔
      σ (globalDim ℂ (γ.Component 1)) = (fusionGlobalFPDim (C := γ.Component 1) ℂ : ℂ) := by
  rw [γ.globalDim_eq_card_support_mul, γ.globalFPDim_eq_card_support_mul,
    map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact mul_right_inj' (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- No faithfulness or finiteness hypothesis on the grading group. -/
theorem pseudoUnitary_iff_neutral :
    IsPseudoUnitary C ↔ IsPseudoUnitary (γ.Component 1) := by
  rw [isPseudoUnitary_iff_globalDim, isPseudoUnitary_iff_globalDim]
  exact γ.conjugate_dimension_iff_neutral 1

end Complex
end CatLib.FusionGrading
