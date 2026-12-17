/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:30:24 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Centralizer
public import CatLib.TensorCategory.Crossed.Faithful
public import CatLib.FusionCategory.Dimension.CentralizerFormula

/-! # Faithfulness and the transparent part of the representation subcategory

The correction factor in Müger's dimension formula for `E ⊆ Cᴳ` detects
exactly whether the grading uses every element of `G`.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib
open EquivariantObject
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

namespace ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

/-- Müger's dimension formula has no correction precisely when `S ∩ C' = Vec`. -/
theorem inf_mugerCenter_eq_trivial_iff (S : ClosedSimpleClasses k C) :
    S ⊓ (⊤ : ClosedSimpleClasses k C).centralizer = trivial k ↔
      S.fpDim * S.centralizer.fpDim = fusionGlobalFPDim (C := C) k := by
  let T := S ⊓ (⊤ : ClosedSimpleClasses k C).centralizer
  rw [S.fpDim_mul_centralizer]
  constructor
  · intro h
    rw [h, fpDim_trivial, mul_one]
  · intro h
    have pos : 0 < fusionGlobalFPDim (C := C) k := by
      rw [← fpDim_top]
      exact fpDim_pos _
    have eq : T.fpDim = 1 := mul_left_cancel₀ pos.ne' (h.trans (mul_one _).symm)
    by_contra ne
    have lt := strictMono_fpDim (lt_of_le_of_ne T.trivial_le (Ne.symm ne))
    rw [fpDim_trivial, eq] at lt
    exact lt_irrefl _ lt

end ClosedSimpleClasses

namespace CrossedBraiding
variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]
  [Fintype G] [CharZero k] {γ : FusionGrading k C G} (B : CrossedBraiding γ)

/-- The grading is faithful iff the only transparent equivariant objects
supported on the tensor unit are sums of equivariant tensor units. -/
theorem faithful_iff_inf_mugerCenter :
    letI := B.gaugedFusion
    γ.IsFaithful ↔ unitClasses k G C ⊓ (⊤ : ClosedSimpleClasses k (EquivariantObject G C)).centralizer =
      ClosedSimpleClasses.trivial k := by
  let := B.gaugedFusion
  let := SimpleClass.fintype k (EquivariantObject G C)
  rw [ClosedSimpleClasses.inf_mugerCenter_eq_trivial_iff, B.centralizer_unitClasses,
    fpDim_unitClasses, B.fpDim_neutralEquivariants, EquivariantObject.globalFPDim,
    γ.faithful_iff_fpDim]
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  exact ⟨fun h => congrArg _ h.symm, fun h => (mul_left_cancel₀ hn h).symm⟩

end CrossedBraiding
end CatLib
