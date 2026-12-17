/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:40:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiImage
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.Dimension.MoritaIntegrality
public import CatLib.FusionCategory.NondegenerateImage

/-! # Modularization of braided Tambara–Yamagami categories

Natale, arXiv:1110.1686, Theorem 6.5. The proof works for every
dominant braided tensor functor into a nondegenerate fusion category.
It uses neither a presentation of the source by a bicharacter nor
an explicit construction of the modularization.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Ordinary Tambara–Yamagami rules have just one noninvertible simple
up to isomorphism. Existence is part of nonpointedness. -/
structure HasTambaraYamagamiRules (C : Type*) [Category* C] [Abelian C]
    [MonoidalCategory C] [RigidCategory C] : Prop extends HasGeneralizedTambaraYamagamiRules C where
  unique : ∀ X Y : C, Simple X → Simple Y → ¬ IsTensorInvertible X →
    ¬ IsTensorInvertible Y → Nonempty (X ≅ Y)

section Integral
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal]

/-- Integrality is detected by any dominant tensor functor. -/
theorem integral_iff_of_dominant (dom : IsDominant F) :
    IsIntegralFusion (C := C) k ↔ IsIntegralFusion (C := D) k := by
  let := SimpleClass.fintype k D
  have eq := fusionFPDim_map k F (fun U V => (Functor.Monoidal.μIso F U V).symm)
    (Functor.Monoidal.εIso F).symm
  constructor
  · intro h Y
    apply (integralClasses_iff k Y).mp
    intro j _
    obtain ⟨i, r⟩ := TensorConstituents.surjective_of_dominant k F dom j
    change ∃ f : j.rep ⟶ F.obj i.rep, f ≠ 0 at r
    exact integral_fpDim_constituent k (X := F.obj i.rep) (by rw [eq]; exact h _)
      j (Module.finrank_pos_iff_exists_ne_zero.mpr r).ne'
  · intro h X
    rw [← eq X]
    exact h _

end Integral

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]

/-- A nondegenerate category with generalized Tambara–Yamagami rules
cannot be integral. -/
theorem HasGeneralizedTambaraYamagamiRules.not_integral [CharZero k]
    (h : HasGeneralizedTambaraYamagamiRules C) (nd : IsMugerNondegenerate C) :
    ¬ IsIntegralFusion (C := C) k := by
  let := SimpleClass.fintype k C
  intro int
  apply h.nonpointed
  intro X sx
  by_contra nx
  have sq := h.fpDim_sq_two k nd (i := SimpleClass.of X)
    (fun inv => nx (inv.of_iso (SimpleClass.repOfIso X)))
  obtain ⟨n, e⟩ := int (SimpleClass.of X).rep
  rw [e] at sq
  have q : n ^ 2 = (2 : ℤ) := by exact_mod_cast sq
  rcases (show n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with a|a|a|a|a <;> nlinarith

variable (F : C ⥤ D) [F.Additive] [F.Braided]

/-- Natale 6.5(i), also for generalized rules. -/
theorem HasGeneralizedTambaraYamagamiRules.integral_iff_pointed [CharZero k]
    (h : HasGeneralizedTambaraYamagamiRules C) (dom : IsDominant F) (nd : IsMugerNondegenerate D) :
    IsIntegralFusion (C := C) k ↔ IsPointedTensorCategory (C := D) := by
  rw [integral_iff_of_dominant k F dom]
  exact ⟨fun int => Classical.byContradiction fun np => (h.of_dominant k F dom np).not_integral k nd int,
    integral_of_pointed k⟩

namespace HasTambaraYamagamiRules
variable (h : HasTambaraYamagamiRules C)
include k h

/-- All invertibles fix the unique noninvertible simple. -/
theorem adjoint_eq_pointed :
    adjointSubcategory (⊤ : ObjectProperty C) = pointedSubcategory := by
  let := SimpleClass.fintype k C
  have ex : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep := by
    by_contra! all
    exact h.nonpointed fun X _ => (all (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X)
  obtain ⟨i, ni⟩ := ex
  apply le_antisymm (h.adjoint_le_pointed k)
  rw [h.adjoint_eq_stabilizer k ni, ← ClosedSimpleClasses.invertibles_property k C]
  apply (ClosedSimpleClasses.property_le_iff ..).mpr
  intro g hg
  change IsTensorInvertible g.rep at hg
  let := hg.isEquivalence_tensorLeft
  exact ⟨hg, h.unique _ _ (simple_obj (tensorLeft g.rep) i.rep) inferInstance
    (fun v => ni (IsTensorInvertible.cancel_left hg v)) ni⟩

/-- The pointed part of a braided Tambara–Yamagami category is symmetric. -/
theorem centralizes_invertibles {X Y : C} (hx : IsTensorInvertible X)
    (hy : IsTensorInvertible Y) : Centralizes X Y := by
  let := SimpleClass.fintype k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have c := braidedCentralizer_adjoint_eq_commutator (⊤ : ClosedSimpleClasses k C)
  rw [ClosedSimpleClasses.property_top, h.adjoint_eq_pointed k] at c
  have a : braidedCentralizer (pointedSubcategory (D := C)) X := by
    rw [c]
    intro T _ _ gen
    apply gen X
    refine ⟨hx.simple, ?_⟩
    rw [← centralizerClasses_property k]
    let S := centralizerClasses k (⊤ : ObjectProperty C)
    obtain ⟨_, _⟩ := hx.pairing_isIso (Xᘁ : C)
    exact S.isTensor.of_iso (asIso (η_ X (Xᘁ : C))) S.isTensor.unit
  exact a Y (fun _ _ _ gen => gen _ hy)

variable [F.Faithful]

/-- Symmetry of the pointed part descends in the nonpointed case,
since all invertibles then lift to invertibles. -/
theorem pointed_image_symmetric (dom : IsDominant F) (np : ¬ IsPointedTensorCategory (C := D)) :
    pointedSubcategory (D := D) ≤ braidedCentralizer pointedSubcategory := by
  let := SimpleClass.fintype k D
  have lift (X : D) (hx : IsTensorInvertible X) :
      ∃ i : SimpleClass C, IsTensorInvertible i.rep ∧ Nonempty (X ≅ F.obj i.rep) := by
    let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
    let := hx.simple
    obtain ⟨i, r⟩ := TensorConstituents.surjective_of_dominant k F dom (SimpleClass.of X)
    have hi := (h.invertible_iff_of_occurs k F dom np r).mp (hx.of_iso (SimpleClass.repOfIso X).symm)
    obtain ⟨e⟩ := TensorConstituents.iso_of_invertible k F r hi
    exact ⟨i, hi, ⟨(SimpleClass.repOfIso X).symm ≪≫ e⟩⟩
  unfold pointedSubcategory
  rw [braidedCentralizer_tensorSerreClosure (k := k), ← centralizerClasses_property k]
  let S := centralizerClasses k (IsTensorInvertible (C := D))
  intro V hv
  apply hv S.property S.isTensor (S.isTensor.serre k)
  intro X hx
  rw [show S.property = _ from centralizerClasses_property k _]
  intro Y hy
  obtain ⟨i, hi, ⟨e⟩⟩ := lift X hx
  obtain ⟨j, hj, ⟨f⟩⟩ := lift Y hy
  have comm := (centralizes_map_iff F _ _).mpr (h.centralizes_invertibles k hi hj)
  exact ((comm.symm.of_mono_right e.hom).symm.of_mono_right f.hom)

/-- Natale 6.5(ii). The nonintegral case has a braided Ising target,
i.e. the target itself is nonpointed of Frobenius–Perron dimension four. -/
theorem ising_of_not_integral [CharZero k] (dom : IsDominant F) (nd : IsMugerNondegenerate D)
    (ni : ¬ IsIntegralFusion (C := C) k) :
    fusionGlobalFPDim (C := D) k = 4 ∧ ¬ IsPointedTensorCategory (C := D) := by
  let := SimpleClass.fintype k D
  have np := mt (h.integral_iff_pointed k F dom nd).mpr ni
  have g := h.of_dominant k F dom np
  have le := h.pointed_image_symmetric k F dom np
  rw [(adjoint_pointed_centralizers (k := k) nd).2] at le
  have eq := le_antisymm le (g.adjoint_le_pointed k)
  rw [← ClosedSimpleClasses.invertibles_property k D, ← fusionUniversalGrading_neutral k D] at eq
  have e : ClosedSimpleClasses.invertibles k D = (fusionUniversalGrading k D).neutralClasses :=
    le_antisymm ((ClosedSimpleClasses.property_le_iff ..).mp eq.le)
      ((ClosedSimpleClasses.property_le_iff ..).mp eq.ge)
  exact ⟨by rw [g.global_eq_twice_pointed k, e, g.neutral_fpDim_two k nd]; norm_num, np⟩

end HasTambaraYamagamiRules
end CatLib
