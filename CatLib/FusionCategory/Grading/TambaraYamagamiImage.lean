/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:39:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ImageConstituents
public import CatLib.FusionCategory.Grading.TambaraYamagamiDimension

/-! # Dominant tensor images of generalized Tambara–Yamagami categories

If the target is nonpointed, an invertible constituent comes only from
an invertible simple. The generalized fusion rules descend as well.
No braiding is needed for either conclusion.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem IsTensorInvertible.cancel_left {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {X Y : C} (hx : IsTensorInvertible X)
    (h : IsTensorInvertible (X ⊗ Y)) : IsTensorInvertible Y := by
  obtain ⟨_, _⟩ := hx.pairing_isIso (Xᘁ : C)
  exact ((hx.dual (Xᘁ : C)).tensor h).of_iso
    ((α_ _ _ _).symm ≪≫ (asIso (ε_ X (Xᘁ : C)) ⊗ᵢ Iso.refl Y) ≪≫ λ_ Y)

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal]
local notation "R" => TensorConstituents.ofFunctor k F

theorem TensorConstituents.surjective_of_dominant (dom : IsDominant F)
    (j : SimpleClass D) : ∃ i, (R).occurs i j := by
  obtain ⟨i, ⟨r⟩⟩ := IsDominant.exists_simple_retract_of_semisimple
    (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) F dom j.rep
  exact ⟨i, r.i, fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ z)⟩

theorem TensorConstituents.iso_of_invertible {i : SimpleClass C} {x : SimpleClass D}
    (r : (R).occurs i x) (hi : IsTensorInvertible i.rep) :
    Nonempty (x.rep ≅ F.obj i.rep) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let := (hi.map F).simple
  change ∃ f : x.rep ⟶ F.obj i.rep, f ≠ 0 at r
  obtain ⟨f, hf⟩ := r
  let := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

theorem TensorConstituents.invertible_of_occurs {i : SimpleClass C} {x : SimpleClass D}
    (r : (R).occurs i x) (hi : IsTensorInvertible i.rep) : IsTensorInvertible x.rep :=
  (hi.map F).of_iso (TensorConstituents.iso_of_invertible k F r hi).some.symm

namespace HasGeneralizedTambaraYamagamiRules
variable (h : HasGeneralizedTambaraYamagamiRules C)
include h

private theorem image_product {i j : SimpleClass C} {x y : SimpleClass D}
    (hi : ¬ IsTensorInvertible i.rep) (hj : ¬ IsTensorInvertible j.rep)
    (r : (R).occurs i x) (s : (R).occurs j y) :
    pointedSubcategory (x.rep ⊗ y.rep) := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  have p := h.product _ _ inferInstance inferInstance hi hj
  rw [← ClosedSimpleClasses.invertibles_property k C] at p
  rw [← ClosedSimpleClasses.invertibles_property k D]
  intro z hz
  obtain ⟨l, t, hl⟩ := (R).mul r s (z := z) hz
  exact TensorConstituents.invertible_of_occurs k F t (p l hl)

/-- The fusion rules descend along any dominant tensor functor
whose target is nonpointed. -/
theorem of_dominant (dom : IsDominant F) (np : ¬ IsPointedTensorCategory (C := D)) :
    HasGeneralizedTambaraYamagamiRules D := by
  refine ⟨np, ?_⟩
  intro X Y sx sy nx ny
  obtain ⟨i, r⟩ := TensorConstituents.surjective_of_dominant k F dom (SimpleClass.of X)
  obtain ⟨j, s⟩ := TensorConstituents.surjective_of_dominant k F dom (SimpleClass.of Y)
  apply (tensorSerreClosure_isTensor IsTensorInvertible).of_iso
    (SimpleClass.repOfIso X ⊗ᵢ SimpleClass.repOfIso Y)
  exact h.image_product k F
    (fun hi => nx ((TensorConstituents.invertible_of_occurs k F r hi).of_iso (SimpleClass.repOfIso X)))
    (fun hj => ny ((TensorConstituents.invertible_of_occurs k F s hj).of_iso (SimpleClass.repOfIso Y))) r s

/-- In the nonpointed case there is no invertible constituent of the
image of a noninvertible simple. -/
theorem invertible_iff_of_occurs (dom : IsDominant F) (np : ¬ IsPointedTensorCategory (C := D))
    {i : SimpleClass C} {x : SimpleClass D} (r : (R).occurs i x) :
    IsTensorInvertible x.rep ↔ IsTensorInvertible i.rep := by
  refine ⟨fun hx => ?_, TensorConstituents.invertible_of_occurs k F r⟩
  by_contra hi
  apply np
  intro Y sy
  by_contra ny
  let y := SimpleClass.of Y
  obtain ⟨j, s⟩ := TensorConstituents.surjective_of_dominant k F dom y
  have nj : ¬ IsTensorInvertible j.rep := fun hj =>
    ny ((TensorConstituents.invertible_of_occurs k F s hj).of_iso (SimpleClass.repOfIso Y))
  have p := h.image_product k F hi nj r s
  let := SimpleClass.fintype k D
  rw [← ClosedSimpleClasses.invertibles_property k D] at p
  let := hx.isEquivalence_tensorLeft
  let : Simple (x.rep ⊗ y.rep) := simple_obj (tensorLeft x.rep) y.rep
  let e := SimpleClass.repOfIso (x.rep ⊗ y.rep)
  have inv : IsTensorInvertible (SimpleClass.of (x.rep ⊗ y.rep)).rep :=
    p _ ⟨e.hom, fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ z)⟩
  exact ny ((IsTensorInvertible.cancel_left hx (inv.of_iso e)).of_iso (SimpleClass.repOfIso Y))

end HasGeneralizedTambaraYamagamiRules
end CatLib
