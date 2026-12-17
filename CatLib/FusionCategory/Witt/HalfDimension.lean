/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:34:14 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.FrobeniusSeparability

/-! # Extensions with local dimension four

If a twist-free connected commutative algebra has simple regular module,
positivity makes its Drinfeld trace nonzero. The resulting separable
algebra gives a dimension-four Witt representative whenever its FP dimension
is half the positive square root of the global dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace FusionCenter.PositiveRibbon

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (hr : PositiveRibbon r)

include hr

/-- The categorical dimension is the global FP dimension for any choice of
double-dual comparisons. -/
theorem categorical_eq_global (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso ℂ s = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  obtain ⟨t,h⟩ := (pseudoUnitary_iff_positiveRibbon.mpr ⟨r,hr⟩ : IsPseudoUnitary C)
  exact (categoricalDimOfIso_independent ℂ s t).trans h

/-- A twist-free connected commutative algebra with simple regular module
in a positive ribbon category is étale. -/
theorem etale_of_simple_regular (A : C) [MonObj A] [IsCommMonObj A]
    [Simple (RightModules.regular A)] (hc : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    (ht : r.θ.hom.app A = 𝟙 A) (hd : 0 < fusionFPDim ℂ A) :
    IsConnectedEtaleAlgebraObject ℂ A := by
  refine ⟨⟨inferInstance, FrobeniusPairing.separable_of_drinfeldTrace ℂ (Mon.mk A) ?_⟩, hc⟩
  intro e
  have t := hr.dimension_eq_fpDim A
  rw [ribbonTrace_id_eq_pivotalDimension] at t
  change quantumDimension ℂ (r.θ.hom.app A ≫ (drinfeldIso A).hom) = _ at t
  erw [ht, Category.id_comp, quantumDimension,
    show leftQuantumTrace (drinfeldIso A).hom = 0 from End.ext e, map_zero] at t
  exact Complex.ofReal_ne_zero.mpr hd.ne' t.symm

end FusionCenter.PositiveRibbon

namespace Witt

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) {r : RibbonStructure C} (hr : PositiveRibbon r)

include hr in
/-- An extension of half the dimension root gives a positive representative
of the same Witt class, of global dimension four and the original charge. -/
theorem exists_four_of_etale [Fintype (SimpleClass C)] (A : C) [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (half : fusionGlobalFPDim (C := C) ℂ = (2 * fusionFPDim ℂ A) ^ 2) :
    ∃ (Y : Model ℂ) (t : RibbonStructure Y.C), classOf (ofCategory ℂ C nd) = classOf Y ∧
      PositiveRibbon t ∧ fusionGlobalFPDim (C := Y.C) ℂ = 4 ∧
      ∀ [Fintype (SimpleClass Y.C)], multiplicativeCentralCharge t = multiplicativeCentralCharge r := by
  let X := ofCategory ℂ C nd
  let := ha.1.1
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  let t := LocalModules.ribbon ℂ A ha r (hr.twist_eq_id ha)
  refine ⟨X.condense A ha, t, condensation X A ha, LocalModules.positiveRibbon A ha hr, ?_, ?_⟩
  · change fusionGlobalFPDim (C := LocalModules A) ℂ = _
    rw [LocalModules.globalFPDim ℂ A ha nd, half, mul_pow, mul_div_cancel_right₀]
    · norm_num
    · exact pow_ne_zero _ (LocalModules.fpDim_pos_of_connectedEtale ℂ ha).ne'
  · intro i
    exact charge_local (X := X) A ha hr

end Witt
end CatLib
