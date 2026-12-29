/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:13:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PointedEquivalence
public import CatLib.FusionCategory.Witt.AnisotropicClasses
public import CatLib.FusionCategory.Witt.IsingCoordinates
public import CatLib.FusionCategory.Witt.PointedField

/-! # Ising models and their Witt classes over a characteristic-zero field

The scalar comparison preserves global dimension and rank. We can therefore
descend the eight complex Ising models, retaining their odd Witt indices.
The choice of index depends on the comparison. Anisotropy identifies each
of these Witt classes with a single braided equivalence class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- The intrinsic condition used to define the Ising subgroup. -/
def Model.IsIsingType (X : Model k) : Prop :=
  fusionGlobalFPDim (C:=X.C) k = 4 ∧ ¬ IsPointedTensorCategory (C:=X.C)

namespace Model.IsIsingType
variable {X Y : Model k}

theorem complex (h : X.IsIsingType) : X.complexRepresentative.IsIsingType :=
  ⟨X.complexRepresentative_dim.trans h.1,mt X.complexRepresentative_pointed.mp h.2⟩

theorem rank (h : X.IsIsingType) : Nat.card (SimpleClass X.C) = 3 := by
  obtain ⟨Q⟩ := Ising.marking_iff.mpr h.complex
  rw [← X.complexRepresentative_rank,← Nat.card_congr Q.indices,Nat.card_fin]

theorem generator (h : X.IsIsingType) :
    isingSubgroup k = AddSubgroup.zmultiples (classOf X) := by
  apply AddSubgroup.map_injective (f:=(fieldComparison k).toAddMonoidHom)
    (fieldComparison k).injective
  rw [fieldComparison_ising,AddMonoidHom.map_zmultiples,
    AddEquiv.coe_toAddMonoidHom,← X.complexRepresentative_class]
  exact X.complexRepresentative.ising_generator h.complex.1 h.complex.2

theorem order (h : X.IsIsingType) : addOrderOf (classOf X) = 16 := by
  rw [← Nat.card_zmultiples,← h.generator,← Nat.card_congr (isingCoordinatesOver k).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]

theorem anisotropic (h : X.IsIsingType) : IsCompletelyAnisotropic k X.C := by
  apply anisotropic_of_lt_eight_of_ne_zero (X:=X) (by rw [h.1]; norm_num)
  intro z
  have t := h.order
  rw [z,addOrderOf_zero] at t
  norm_num at t

theorem eq_iff (h : X.IsIsingType) (g : Y.IsIsingType) :
    classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence k X.C Y.C) :=
  class_eq_iff_braided (X:=X) (Y:=Y) h.anisotropic g.anisotropic

end Model.IsIsingType

variable (k)

theorem exists_isingModelOver (z : Ising.Charge) :
    ∃ X : Model k, X.IsIsingType ∧ fieldComparison k (classOf X) = classOf z.model := by
  let x := (fieldComparison k).symm (classOf z.model)
  have r : Nat.card (SimpleClass z.model.C) = 3 := by
    rw [← Nat.card_congr z.marking.indices,Nat.card_fin]
  have p : fieldComparison k x = classOf z.model := (fieldComparison k).apply_symm_apply _
  obtain ⟨X,e,c,d⟩ := (fieldComparison_representative k x 3 4).mp
    ⟨z.model,p.symm,r,z.globalDim⟩
  exact ⟨X,⟨d,fun t => by
    have w := X.pointed_iff_nat_card.mp t
    norm_num [d,c] at w⟩,by rw [e,p]⟩

/-- The chosen model is numbered by the complex charge under the scalar comparison. -/
def isingModelOver (z : Ising.Charge) : Model k :=
  (exists_isingModelOver k z).choose

theorem isingModelOver_type (z : Ising.Charge) : (isingModelOver k z).IsIsingType :=
  (exists_isingModelOver k z).choose_spec.1

theorem isingModelOver_class (z : Ising.Charge) :
    fieldComparison k (classOf (isingModelOver k z)) = classOf z.model :=
  (exists_isingModelOver k z).choose_spec.2

theorem isingModelOver_index (z : Ising.Charge) :
    classOf (isingModelOver k z) = (isingCoordinatesOver k z.wittIndex).val := by
  apply (fieldComparison k).injective
  rw [isingModelOver_class,isingCoordinatesOver_val,z.class_eq_index]

/-- The even residues are precisely the pointed part of the Ising subgroup. -/
theorem isingCoordinatesOver_pointed_iff (a : ZMod 16) :
    (isingCoordinatesOver k a).val ∈ pointedSubgroup k ↔ Even a.val := by
  rw [← AddSubgroup.mem_map_iff_mem (f:=(fieldComparison k).toAddMonoidHom)
    (fieldComparison k).injective,fieldComparison_pointed,
    AddEquiv.coe_toAddMonoidHom,isingCoordinatesOver_val,SuperWitt.isingEquiv_pointed_iff]

theorem existsUnique_isingModelOver_iff (x : WittGroup k) :
    (∃! z, classOf (isingModelOver k z) = x) ↔
      x ∈ isingSubgroup k ∧ x ∉ pointedSubgroup k := by
  have e (z : Ising.Charge) :
      classOf (isingModelOver k z) = x ↔ classOf z.model = fieldComparison k x := by
    rw [← (fieldComparison k).injective.eq_iff,isingModelOver_class]
  simp_rw [e]
  rw [Ising.existsUnique_charge_iff,← fieldComparison_ising k,← fieldComparison_pointed k]
  exact and_congr (AddSubgroup.mem_map_iff_mem (fieldComparison k).injective)
    (not_congr (AddSubgroup.mem_map_iff_mem (fieldComparison k).injective))

namespace Model.IsIsingType
variable {k} {X : Model k}

theorem not_pointed_class (h : X.IsIsingType) : classOf X ∉ pointedSubgroup k := by
  intro p
  have q := addOrderOf_dvd_of_nsmul_eq_zero (pointed_exponent p)
  rw [h.order] at q
  norm_num at q

theorem mem (h : X.IsIsingType) : classOf X ∈ isingSubgroup k :=
  AddSubgroup.subset_closure ⟨X,h.1,h.2,rfl⟩

theorem unique_representative (h : X.IsIsingType) :
    ∃! z, classOf X = classOf (isingModelOver k z) := by
  obtain ⟨z,e,t⟩ := (existsUnique_isingModelOver_iff k (classOf X)).mpr
    ⟨h.mem,h.not_pointed_class⟩
  exact ⟨z,e.symm,fun w q => t w q.symm⟩

theorem unique_model (h : X.IsIsingType) :
    ∃! z, Nonempty (LinearBraidedEquivalence k X.C (isingModelOver k z).C) := by
  simpa only [fun z => h.eq_iff (isingModelOver_type k z)] using h.unique_representative

end Model.IsIsingType

theorem isingClass_iff (x : WittGroup k) :
    (∃ X : Model k, X.IsIsingType ∧ classOf X = x) ↔
      x ∈ isingSubgroup k ∧ x ∉ pointedSubgroup k := by
  constructor
  · rintro ⟨X,h,rfl⟩
    exact ⟨h.mem,h.not_pointed_class⟩
  intro h
  obtain ⟨z,e,_⟩ := (existsUnique_isingModelOver_iff k x).mpr h
  exact ⟨_,isingModelOver_type k z,e⟩

/-- The nonpointed part of the Ising subgroup has rank-three representatives
of dimension four and these are all the classes with such representatives. -/
theorem ising_representative_iff (x : WittGroup k) :
    HasRepresentative x 3 4 ↔ x ∈ isingSubgroup k ∧ x ∉ pointedSubgroup k := by
  rw [← isingClass_iff]
  constructor
  · rintro ⟨X,rfl,r,d⟩
    exact ⟨X,⟨d,fun p => by
      have t := X.pointed_iff_nat_card.mp p
      norm_num [r,d] at t⟩,rfl⟩
  rintro ⟨X,h,rfl⟩
  exact ⟨X,rfl,h.rank,h.1⟩

theorem ising_classified :
    ClassifiedBy (modelEquivalence (fun X : Model k => X.IsIsingType))
      (fun X => classOf X.val) (fun x => ∃ X : Model k, X.IsIsingType ∧ classOf X = x) :=
  anisotropic_classified _ (fun _ h => h.anisotropic)

def isingClasses : Ising.Charge ≃
    {x : WittGroup k // ∃ X : Model k, X.IsIsingType ∧ classOf X = x} :=
  representedClasses (isingModelOver k) (isingModelOver_type k) (fun _ h => h.unique_representative)

theorem card_isingClasses :
    Nat.card {x : WittGroup k // ∃ X : Model k, X.IsIsingType ∧ classOf X = x} = 8 :=
  (Nat.card_congr (isingClasses k).symm).trans Ising.Charge.card

theorem card_ising_braided :
    Nat.card (Quotient (modelEquivalence (fun X : Model k => X.IsIsingType))) = 8 := by
  rw [Nat.card_congr (ising_classified k).classesEquiv,card_isingClasses]

section Unbundled
variable {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (d : fusionGlobalFPDim (C:=C) k = 4) (np : ¬ IsPointedTensorCategory (C:=C))
include d np

theorem exists_ising_model :
    ∃ X : Model k, X.IsIsingType ∧ Nonempty (LinearBraidedEquivalence k C X.C) := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨_,X,⟨e⟩,_⟩ := SuperWitt.kernel_generated_by_ising d np
  exact ⟨X,⟨(fusionGlobalFPDim_equivalence k e.equiv).symm.trans d,
    mt (pointed_iff_of_monoidal_equivalence e.equiv).mpr np⟩,⟨e⟩⟩

/-- Dimension four and nonpointedness identify exactly the eight braided
forms in all object and morphism universes. -/
theorem unique_ising_form :
    ∃! z, Nonempty (LinearBraidedEquivalence k C (isingModelOver k z).C) := by
  obtain ⟨X,h,⟨e⟩⟩ := exists_ising_model k d np
  exact unique_model_of_equivalence (X:=X) (isingModelOver k) e h.unique_model

end Unbundled

end CatLib.Witt
