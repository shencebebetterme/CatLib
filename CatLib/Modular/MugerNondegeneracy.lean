/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:14:36 +08:00
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Muger

public import CatLib.CategoryTheory.Monoidal.SumOfUnits
public import CatLib.FusionCategory.MugerCentralizer
public import CatLib.Modular.Centralizer

/-! # Triviality of the Müger center

A braided fusion category is nondegenerate when its transparent objects are
exactly the finite direct sums of the tensor unit. This can be checked on
simple representatives. An invertible categorical S-matrix implies this
condition for the underlying braided category. See EGNO, §§8.19–8.20.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A simple object which is a finite sum of units represents the unit class. -/
theorem unitClass_of_isSumOfTensorUnits (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] (i : SimpleClass C) (h : IsSumOfTensorUnits i.rep) :
    i = fusionUnitClass k := by
  obtain ⟨n, ⟨e⟩⟩ := h
  let V (_ : Fin n) := 𝟙_ C
  have component : ∃ j, e.hom ≫ biproduct.π V j ≠ 0 := by
    by_contra! hz
    have zero : e.hom = 0 := by
      apply biproduct.hom_ext
      intro j
      simpa only [zero_comp] using hz j
    exact id_nonzero i.rep (by simpa [zero] using e.hom_inv_id.symm)
  obtain ⟨j, nz⟩ := component
  let := FusionCategory.simpleUnit (C := C) k
  let := isIso_of_hom_simple nz
  exact i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨asIso (e.hom ≫ biproduct.π V j)⟩).trans rfl)

/-- A braided category with finite biproducts has trivial Müger center when all and
only sums of units are transparent. -/
def IsMugerNondegenerate (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [HasZeroMorphisms C] [HasFiniteBiproducts C] : Prop :=
  braidedCentralizer (⊤ : ObjectProperty C) = IsSumOfTensorUnits

/-- In the presence of finite biproducts, triviality is equality with the
subcategory of sums of tensor units. -/
theorem hasTrivialMugerCenter_iff_isMugerNondegenerate {C : Type*} [Category* C]
    [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [HasFiniteBiproducts C]
    [MonoidalPreadditive C] :
    HasTrivialMugerCenter C ↔ IsMugerNondegenerate C := by
  constructor
  · intro h
    funext X
    apply propext
    constructor
    · intro hx
      obtain ⟨n,b,⟨hb⟩,⟨e⟩⟩ := h X hx
      exact ⟨n,⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
    · rintro ⟨n,⟨e⟩⟩ Y _
      exact ((Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ C)
        (fun _ => (Centralizes.unit_left Y).symm)).of_mono_right e.hom).symm
  · intro h X hx
    have hx' : IsSumOfTensorUnits X := le_of_eq h X hx
    obtain ⟨n,he⟩ := hx'
    exact ⟨n,biproduct.bicone _,⟨biproduct.isBilimit _⟩,he⟩

variable (k : Type*) [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]

include k in
/-- In a braided fusion category an object is transparent if it centralizes every simple. -/
theorem transparent_iff_simple (X : C) : braidedCentralizer (⊤ : ObjectProperty C) X ↔
    ∀ j : SimpleClass C, Centralizes X j.rep := by
  refine ⟨fun h j => h j.rep trivial, fun h Y _ => ?_⟩
  obtain ⟨n,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k Y
  exact (Centralizes.biproduct_right (fun i => (v i).rep) (fun i => h (v i))).of_mono_right e.hom

include k in
/-- Triviality of the full Müger center is equivalent to the simple unit being
its only simple class. -/
theorem isMugerNondegenerate_iff : IsMugerNondegenerate C ↔
    ∀ i : SimpleClass C, (∀ j : SimpleClass C, Centralizes i.rep j.rep) → i = fusionUnitClass k := by
  constructor
  · intro nd i h
    have htr := (transparent_iff_simple k i.rep).mpr h
    exact unitClass_of_isSumOfTensorUnits k i ((congrFun nd i.rep).mp htr)
  · intro unique
    funext X
    apply propext
    constructor
    · intro h
      obtain ⟨n,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k X
      let V (a : Fin n) := (v a).rep
      have hv (a : Fin n) : v a = fusionUnitClass k := by
        have tr := (braidedCentralizer (⊤ : ObjectProperty C)).prop_of_mono (biproduct.ι V a ≫ e.inv) h
        exact unique (v a) ((transparent_iff_simple k _).mp tr)
      exact ⟨n, ⟨e ≪≫ biproduct.mapIso (fun a =>
        eqToIso (congrArg SimpleClass.rep (hv a)) ≪≫ fusionUnitClassRepIso k)⟩⟩
    · rintro ⟨n, ⟨e⟩⟩ Y _
      exact ((Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ C)
        (fun _ => (Centralizes.unit_left Y).symm)).of_mono_right e.hom).symm

/-- In a ribbon fusion category with invertible S-matrix, the Müger center
consists exactly of the finite sums of the tensor unit. -/
theorem RibbonStructure.isMugerNondegenerate_of_isModular (r : RibbonStructure C) (h : r.IsModular k) :
    IsMugerNondegenerate C := by
  let := PremodularCategory.ofRibbon k r
  let := ModularFusionCategory.ofModular k h
  exact (isMugerNondegenerate_iff k).mpr fun i => (ModularFusionCategory.centralizes_simples_iff k i).mp

end CatLib
