/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:48:47 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.FusionCategory.Dimension.Embedding
public import CatLib.FusionCategory.Dimension.MugerCentralizer

/-! # Müger's centralizer dimension formula

Embed a braided fusion category into its nondegenerate Drinfeld center by
the positive section. The join with the negative section has centralizer
the positive lift of the original centralizer. The intersection measures
the ambient-transparent objects in the subcategory.
See EGNO, *Tensor Categories*, Theorem 8.21.5.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

private theorem halfBraiding_ext {C : Type*} [Category* C] [MonoidalCategory C] {X : C}
    (a b : HalfBraiding X) (h : ∀ T, (a.β T).hom = (b.β T).hom) : a = b := by
  cases a
  cases b
  congr
  funext T
  exact Iso.ext (h T)

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts fusionCategory_center FusionCategory.center
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k (Center C)
local notation "H" => positiveClasses k C
local notation "N" => negativeClasses k C
local notation "P" => Center.ofBraided C
set_option quotPrecheck false in
local notation "W" => (⊤ : ClosedSimpleClasses k C).centralizer

/-- The positive lift of a fusion subcategory inside the Drinfeld center. -/
def positiveImage (S : ClosedSimpleClasses k C) : ClosedSimpleClasses k (Center C) := H ⊓ underlyingClasses S

variable [Fintype (SimpleClass (Center C))]

omit [Fintype (SimpleClass (Center C))] in
theorem positiveImage_property (S : ClosedSimpleClasses k C) (Z : Center C) :
    (positiveImage S).property Z ↔ (∀ U, (Z.2.β U).hom = (β_ Z.1 U).hom) ∧ S.property Z.1 := by
  rw [positiveImage, ClosedSimpleClasses.property_inf]
  exact and_congr (positiveClasses_property Z) (underlyingClasses_property S Z)

omit [Fintype (SimpleClass (Center C))] [Fintype (SimpleClass C)] in
omit [IsAlgClosed k] [CharZero k] in
private theorem positive_eq (Z : Center C) (h : ∀ U, (Z.2.β U).hom = (β_ Z.1 U).hom) :
    Z = (P).obj Z.1 := by
  rcases Z with ⟨X,b⟩
  apply congrArg (fun c : HalfBraiding X => (⟨X,c⟩ : Center C))
  exact halfBraiding_ext _ _ h

omit [Fintype (SimpleClass (Center C))] [Fintype (SimpleClass C)] in
private theorem negative_eq (Z : Center C) (h : (N).property Z) :
    Z = reverseBraided.obj Z.1 := by
  rcases Z with ⟨X,b⟩
  apply congrArg (fun c : HalfBraiding X => (⟨X,c⟩ : Center C))
  exact halfBraiding_ext _ _ ((negativeClasses_property _).mp h)

omit [Fintype (SimpleClass (Center C))] in
/-- Simple labels of a positive image, together with their representatives. -/
theorem positiveImage_labels (S : ClosedSimpleClasses k C) :
    ∃ e : S.Label ≃ (positiveImage S).Label,
      ∀ i, Nonempty ((e i).val.rep ≅ (P).obj i.val.rep) := by
  let : (P).Additive := {map_add := by intros; apply Center.ext; rfl}
  apply S.exists_labelEquiv_of_embedding _ P (centerOfBraidedFullyFaithful (C := C))
  · intro i
    let : Simple ((Center.forget C).obj ((P).obj i.rep)) := inferInstanceAs (Simple i.rep)
    exact (Center.forget C).simple_of_simple_obj _
  · intro X
    rw [positiveImage_property]
    exact ⟨And.right, fun h => ⟨fun _ => rfl,h⟩⟩
  · intro Z h
    exact ⟨Z.1,⟨eqToIso (positive_eq Z ((positiveImage_property S Z).mp h).1).symm⟩⟩

theorem fpDim_positiveImage (S : ClosedSimpleClasses k C) : (positiveImage S).fpDim = S.fpDim := by
  let : (P).Additive := {map_add := by intros; apply Center.ext; rfl}
  obtain ⟨e,he⟩ := positiveImage_labels S
  exact S.fpDim_eq_of_labelEquiv _ P e he

omit [Fintype (SimpleClass (Center C))] [Fintype (SimpleClass C)] in
/-- The analogous correspondence for the negative section. -/
theorem negativeClasses_labels :
    ∃ e : (⊤ : ClosedSimpleClasses k C).Label ≃ (N).Label,
      ∀ i, Nonempty ((e i).val.rep ≅ reverseBraided.obj i.val.rep) := by
  let F := reverseBraided (A := C)
  let : F.Additive := {map_add := by intros; apply Center.ext; rfl}
  let ff : F.FullyFaithful := {preimage f := f.f}
  apply ClosedSimpleClasses.exists_labelEquiv_of_embedding _ _ F ff
  · intro i
    let : Simple ((Center.forget C).obj (F.obj i.rep)) := inferInstanceAs (Simple i.rep)
    exact (Center.forget C).simple_of_simple_obj _
  · intro X
    exact ⟨fun _ => by rw [ClosedSimpleClasses.property_top]; trivial,
      fun _ => (negativeClasses_property _).mpr (fun _ => rfl)⟩
  · intro Z h
    exact ⟨Z.1,⟨eqToIso (negative_eq Z h).symm⟩⟩

theorem fpDim_negativeClasses : (N).fpDim = fusionGlobalFPDim (C := C) k := by
  let F := reverseBraided (A := C)
  let : F.Additive := {map_add := by intros; apply Center.ext; rfl}
  let : F.Monoidal := by
    let := reverseBraiding C
    exact inferInstanceAs ((Center.ofBraided C).Monoidal)
  obtain ⟨e,he⟩ := negativeClasses_labels (k := k) (C := C)
  rw [← ClosedSimpleClasses.fpDim_top]
  exact ClosedSimpleClasses.fpDim_eq_of_labelEquiv _ _ F e he

variable (S : ClosedSimpleClasses k C)

omit [Fintype (SimpleClass (Center C))] in
theorem inf_negativeClasses : positiveImage S ⊓ N = positiveImage (S ⊓ W) := by
  apply SetLike.ext
  intro z
  change (positiveImage S).mem z ∧ (N).mem z ↔ (positiveImage (S ⊓ W)).mem z
  rw [← (positiveImage S).simple_rep, ← (N).simple_rep, ← (positiveImage (S ⊓ W)).simple_rep,
    positiveImage_property, positiveImage_property, negativeClasses_property, ClosedSimpleClasses.property_inf]
  change ((_ ∧ S.property z.rep.1) ∧ _) ↔ _ ∧ S.property z.rep.1 ∧ (W).property z.rep.1
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
  constructor
  · rintro ⟨⟨p,hs⟩,n⟩
    exact ⟨p,hs,fun U _ => (centralizes_iff_braiding ..).mpr ((p U).symm.trans (n U))⟩
  · rintro ⟨p,hs,c⟩
    exact ⟨⟨p,hs⟩,fun U => (p U).trans ((centralizes_iff_braiding ..).mp
      (c U (by rw [ClosedSimpleClasses.property_top]; trivial)))⟩

omit [Fintype (SimpleClass (Center C))] in
/-- Centralizing the join with the negative section is equivalent to being a
positive lift of an object centralizing the original subcategory. -/
theorem centralizer_join_negative : (positiveImage S ⊔ N).centralizer = positiveImage S.centralizer := by
  apply SetLike.ext
  intro z
  change (positiveImage S ⊔ N).centralizer.mem z ↔ (positiveImage S.centralizer).mem z
  rw [← (positiveImage S ⊔ N).centralizer.simple_rep, ← (positiveImage S.centralizer).simple_rep,
    ClosedSimpleClasses.centralizer_sup, ClosedSimpleClasses.property_inf, positiveImage_property]
  change (positiveImage S).centralizer.property z.rep ∧ (N).centralizer.property z.rep ↔ _
  simp only [ClosedSimpleClasses.centralizer, centralizerClasses_property]
  constructor
  · rintro ⟨a,n⟩
    have pos (U : C) := (centralizes_negative_iff z.rep U).mp (n _ ((negativeClasses_property _).mpr (fun _ => rfl)))
    exact ⟨pos,fun U h => (centralizes_iff_braiding ..).mpr ((pos U).symm.trans
      ((centralizes_positive_iff z.rep U).mp (a _ ((positiveImage_property S _).mpr ⟨fun _ => rfl,h⟩))))⟩
  · rintro ⟨pos,c⟩
    constructor
    · intro Z h
      obtain ⟨p,hs⟩ := (positiveImage_property S Z).mp h
      exact (positive_eq Z p).symm ▸ (centralizes_positive_iff z.rep Z.1).mpr
        ((pos _).trans ((centralizes_iff_braiding ..).mp (c _ hs)))
    · intro Z h
      exact (negative_eq Z h).symm ▸ (centralizes_negative_iff z.rep Z.1).mpr (pos _)

end CatLib.FusionCenter

namespace CatLib.ClosedSimpleClasses
open FusionCenter
attribute [local instance] centerRigid
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- Müger's formula for every fusion subcategory of a braided fusion category.
The correction factor is the FP dimension of its intersection with the ambient Müger center. -/
theorem fpDim_mul_centralizer :
    S.fpDim * S.centralizer.fpDim =
      fusionGlobalFPDim (C := C) k * (S ⊓ (⊤ : ClosedSimpleClasses k C).centralizer).fpDim := by
  classical
  let := FusionCategory.center k C
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := FiniteAbelianCategory.finite_simples (C := Center C) (k := k)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let A := positiveImage S
  let N := negativeClasses k C
  have h := (A ⊔ N).fpDim_mul_centralizer_of_ambient_nondegenerate (isMugerNondegenerate_center k)
  have j := A.fpDim_mul_eq_sup_mul_inf N
  rw [centralizer_join_negative, fpDim_positiveImage, globalFPDim_center] at h
  rw [inf_negativeClasses, fpDim_positiveImage, fpDim_positiveImage, fpDim_negativeClasses] at j
  have nz : 0 < fusionGlobalFPDim (C := C) k := by rw [← fpDim_top]; exact fpDim_pos _
  apply (mul_right_cancel₀ nz.ne' : _ * fusionGlobalFPDim (C := C) k = _ * _ → _)
  linear_combination j * S.centralizer.fpDim + h * (S ⊓ (⊤ : ClosedSimpleClasses k C).centralizer).fpDim

end CatLib.ClosedSimpleClasses
