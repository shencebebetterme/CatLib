/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:30:47 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.CommonBraidedForm
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.FusionCategory.DrinfeldDimension
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # Braided invariants over a common field of definition

Centralization and the integer values of the Drinfeld trace are
independent of the chosen embedding. So are multiplicities and the
class of the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {K l : Type} {k : Type*} [Field K] [Field k] [Field l]
    {B D : Type 1} {C : Type*} [Category.{0} B] [Category* C] [Category.{0} D]
    [BraidedFusionCategory K B] [BraidedFusionCategory k C] [BraidedFusionCategory l D]

namespace BraidedBaseChange
variable (a : BraidedBaseChange K k B C)
local notation "F" => a.F

theorem multiplicity {X Y Z : B} {U V W : C} (i : U ≅ (F).obj X)
    (j : V ≅ (F).obj Y) (m : W ≅ (F).obj Z) :
    fusionMultiplicity k U V W = Module.finrank K (Z ⟶ X ⊗ Y) :=
  (Linear.homCongr k m ((i ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso (F) X Y)).finrank_eq.trans
    (a.finrank Z _).symm

theorem unit_multiplicity {X : B} {U : C} (i : U ≅ (F).obj X) :
    Module.finrank k (𝟙_ C ⟶ U) = Module.finrank K (𝟙_ B ⟶ X) :=
  (Linear.homCongr k (Functor.Monoidal.εIso (F)) i).finrank_eq.trans (a.finrank _ _).symm

theorem centralizes {X Y : B} {U V : C} (i : U ≅ (F).obj X) (j : V ≅ (F).obj Y) :
    Centralizes U V ↔ Centralizes X Y := by
  rw [← centralizes_map_iff (F)]
  exact ⟨fun h => ((h.of_mono_right j.inv).symm.of_mono_right i.inv).symm,
    fun h => ((h.of_mono_right j.hom).symm.of_mono_right i.hom).symm⟩

/-- Drinfeld dimensions commute with semilinear braided change of scalars. -/
theorem drinfeld_map (X : B) :
    drinfeldDimension k ((F).obj X) = a.field (drinfeldDimension K X) := by
  let Y := (Xᘁ : B)
  let p := mapExactPairing (F) X Y
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  apply smul_left_injective k (id_nonzero (𝟙_ C))
  change drinfeldDimension k ((F).obj X) • 𝟙 (𝟙_ C) = a.field (drinfeldDimension K X) • 𝟙 (𝟙_ C)
  rw [← drinfeldDimension_closure k p]
  change (ε (F) ≫ (F).map (η_ X Y) ≫ δ (F) X Y) ≫ (β_ ((F).obj X) ((F).obj Y)).hom ≫
    μ (F) Y X ≫ (F).map (ε_ X Y) ≫ η (F) = _
  have cl : η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y = drinfeldDimension K X • 𝟙 _ :=
    drinfeldDimension_closure K (inferInstance : ExactPairing X Y)
  simp only [Category.assoc, ← Functor.LaxBraided.braided_assoc, Functor.Monoidal.δ_μ_assoc,
    ← (F).map_comp_assoc, cl, a.map_smul, (F).map_id, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, Functor.Monoidal.ε_η]

theorem drinfeld_int {X : B} {U : C} (i : U ≅ (F).obj X) (n : ℤ) :
    drinfeldDimension k U = n ↔ drinfeldDimension K X = n := by
  have eq : drinfeldDimension k U = drinfeldDimension k ((F).obj X) :=
    quantumDimension_conjugate k i _ _ (drinfeldIso_natural i.hom)
  rw [eq,a.drinfeld_map,← map_intCast a.field, a.field.injective.eq_iff]

end BraidedBaseChange

namespace CommonBraidedForm
variable (r : CommonBraidedForm k l C D)
include r

theorem multiplicity (i j t : SimpleClass C) :
    fusionMultiplicity k i.rep j.rep t.rep =
      fusionMultiplicity l (r.labels i).rep (r.labels j).rep (r.labels t).rep :=
  (r.left.multiplicity (r.leftIso i) (r.leftIso j) (r.leftIso t)).trans
    (r.right.multiplicity (r.rightIso i) (r.rightIso j) (r.rightIso t)).symm

theorem centralizes (i j : SimpleClass C) :
    Centralizes i.rep j.rep ↔ Centralizes (r.labels i).rep (r.labels j).rep :=
  (r.left.centralizes (r.leftIso i) (r.leftIso j)).trans
    (r.right.centralizes (r.rightIso i) (r.rightIso j)).symm

theorem drinfeld_int (i : SimpleClass C) (n : ℤ) :
    drinfeldDimension k i.rep = n ↔ drinfeldDimension l (r.labels i).rep = n :=
  (r.left.drinfeld_int (r.leftIso i) n).trans (r.right.drinfeld_int (r.rightIso i) n).symm

variable [IsAlgClosed k] [IsAlgClosed l]

omit [IsAlgClosed k] [IsAlgClosed l] in
theorem table {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    categoryTable k e = categoryTable l (e.trans r.labels) :=
  funext fun i => funext fun j => funext fun t => r.multiplicity (e i) (e j) (e t)

theorem globalFPDim : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) l := by
  let := SimpleClass.fintype k C
  let e := (Fintype.equivFin (SimpleClass C)).symm
  rw [← categoryTable_globalFPDim k e, r.table, categoryTable_globalFPDim]

theorem fpDim (i : SimpleClass C) :
    fusionFPDim k i.rep = fusionFPDim l (r.labels i).rep := by
  let := SimpleClass.fintype k C
  let e := (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [← categoryTable_fpDim k e, r.table, categoryTable_fpDim]
  rfl

theorem unit : r.labels (fusionUnitClass k) = fusionUnitClass l := by
  let i := fusionUnitClass (C := C) k
  let j := fusionUnitClass (C := D) l
  have eq := (Linear.homCongr k (fusionUnitClassRepIso k) (Iso.refl i.rep)).finrank_eq.trans
    ((r.left.unit_multiplicity (r.leftIso i)).trans
      ((r.right.unit_multiplicity (r.rightIso i)).symm.trans
        (Linear.homCongr l (fusionUnitClassRepIso l) (Iso.refl (r.labels i).rep)).finrank_eq.symm))
  change Module.finrank k (i.rep ⟶ i.rep) = Module.finrank l (j.rep ⟶ (r.labels i).rep) at eq
  rw [simpleClass_hom_finrank,simpleClass_hom_finrank,ite_eq_left rfl] at eq
  by_contra ne
  exact one_ne_zero (eq.trans (ite_eq_right (Ne.symm ne)))

theorem nondegenerate_iff : IsMugerNondegenerate C ↔ IsMugerNondegenerate D := by
  rw [isMugerNondegenerate_iff k,isMugerNondegenerate_iff l]
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := r.labels.surjective i
    intro a
    rw [h j (fun t => (r.centralizes j t).mpr (a _)),r.unit]
  · intro h i a
    apply r.labels.injective
    rw [r.unit]
    apply h
    intro v
    obtain ⟨j,rfl⟩ := r.labels.surjective v
    exact (r.centralizes i j).mp (a j)

end CommonBraidedForm
end CatLib
