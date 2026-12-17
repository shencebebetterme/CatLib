/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:14:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.FusionCategory.Grading.NeutralDescentDimension
public import CatLib.TensorCategory.Crossed.Nondegenerate
public import CatLib.Modular.MugerCriterion

/-! # Global dimension, weak integrality and modularity of gauging

For a faithful `G`-extension `C` with a tensor action, the two factors of
`|G|` in `FPdim(Cᴳ) = |G| ^ 2 * FPdim(C₁)` come from different steps.
The grading contributes the first, equivariantization the second. Neither
dimension nor weak integrality needs the crossed braiding. With that
braiding and compatible ribbon structures, we also have a modularity test.

See Cui–Galindo–Plavnik–Wang, *On Gauging Symmetry of Modular Categories*,
Theorem 2(2)–(3), and Kirillov, *On G-equivariant modular categories*, §10.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace FusionGrading
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C] [NeZero (Fintype.card G : k)]
  (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory

/-- The equivariantization has dimension `|G| ^ 2 * FPdim(C₁)` exactly
when the grading is faithful. Both dimensions use the actual categories. -/
theorem faithful_iff_equivariant_globalFPDim :
    γ.IsFaithful ↔ fusionGlobalFPDim (C := EquivariantObject G C) k =
      (Fintype.card G : ℝ) ^ 2 * fusionGlobalFPDim (C := γ.Component 1) k := by
  rw [γ.faithful_iff_fpDim, γ.globalFPDim_neutral_eq, EquivariantObject.globalFPDim,
    sq, mul_assoc]
  exact (mul_right_inj' (by positivity : (Fintype.card G : ℝ) ≠ 0)).symm

/-- For a faithful grading, `Cᴳ` is weakly integral iff the neutral
component `C₁` is weakly integral. -/
theorem equivariant_weaklyIntegral_iff (hf : γ.IsFaithful) :
    IsWeaklyIntegralFusion (C := EquivariantObject G C) k ↔
      IsWeaklyIntegralFusion (C := γ.Component 1) k := by
  apply weaklyIntegral_iff_of_rational_index k (r := (Fintype.card G : ℚ) ^ 2) (by positivity)
  simpa only [Rat.cast_pow, Rat.cast_natCast] using
    γ.faithful_iff_equivariant_globalFPDim.mp hf

end FusionGrading

namespace CrossedBraiding
variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C] {γ : FusionGrading k C G}
  (B : CrossedBraiding γ)

/-- For ribbons on the gauged and neutral braidings, invertibility of
`S(Cᴳ)` is equivalent to faithfulness of the grading and invertibility of
`S(C₁)`. The two ribbons can be chosen independently. -/
theorem gauging_modular_iff :
    letI := B.gaugedFusion
    letI := B.neutralBraidedFusion
    letI := B.gauging
    letI := B.neutralBraided
    ∀ (r : RibbonStructure (EquivariantObject G C)) (s : RibbonStructure (γ.Component 1)),
      r.IsModular k ↔ γ.IsFaithful ∧ s.IsModular k := by
  let := B.gaugedFusion
  let := B.neutralBraidedFusion
  let := B.gauging
  let := B.neutralBraided
  intro r s
  rw [r.isModular_iff_isMugerNondegenerate_over k, s.isModular_iff_isMugerNondegenerate_over k]
  exact B.gauging_nondegenerate_iff

end CrossedBraiding
end CatLib
