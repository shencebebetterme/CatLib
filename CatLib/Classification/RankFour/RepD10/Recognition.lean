/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:44:52 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Models
public import CatLib.Classification.RankFour.RepD10.Reduction
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.Modular.TwistTransport
public import CatLib.TensorCategory.Functor.Equivalence.Properties
public import CatLib.TensorCategory.Equivalence.BraidedModels

/-! # Braided and ribbon normal forms for the dihedral fusion rule

The choice of the two doublet labels is immaterial. Each braiding allows
exactly one ribbon structure, which is positive. Every braided equivalence
preserves these twists, and all three models become the ordinary
representation category upon forgetting the braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1050000
local notation "T" => RankFour.Model.repD10.table

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {e : Fin 4 ≃ SimpleClass C} {f : Fin 4 ≃ SimpleClass D}
    (h : categoryTable ℂ e = T) (k : categoryTable ℂ f = T)
    [BraidedCategory C] [BraidedCategory D]

/-- The unique isometry class of the quotient quadratic form. -/
def parameter : Fin 3 :=
  letI := BraidedFusionCategory.ofExisting ℂ C
  (braided_model h).choose

theorem comparison : Nonempty (LinearBraidedEquivalence ℂ C (Model (parameter h))) :=
  letI := BraidedFusionCategory.ofExisting ℂ C
  (braided_model h).choose_spec

theorem braided_iff_parameter (t : Fin 3) :
    Nonempty (LinearBraidedEquivalence ℂ C (Model t)) ↔ parameter h = t := by
  constructor
  · rintro ⟨E⟩
    exact (model_braided_iff _ _).mp ⟨(comparison h).some.symm.trans E⟩
  · rintro rfl
    exact comparison h

theorem parameter_model (t : Fin 3) : parameter (model_table t).choose_spec = t :=
  (braided_iff_parameter _ _).mp ⟨.refl⟩

theorem ribbon_iff_parameter (r : RibbonStructure C) (t : Fin 3) :
    IsRibbonEquivalent ℂ r.θ (ribbon t).θ ↔ parameter h = t := by
  let := unique_pivot h
  rw [r.ribbon_iff_braided_of_unique_pivot ℂ (ribbon t),isBraidedEquivalent_iff_nonempty,
    braided_iff_parameter h]

include h

theorem braided_normal_form :
    ∃! t, Nonempty (LinearBraidedEquivalence ℂ C (Model t)) :=
  ⟨_,comparison h,fun t w => ((braided_iff_parameter h t).mp w).symm⟩

theorem ribbon_normal_form (r : RibbonStructure C) :
    ∃! t, IsRibbonEquivalent ℂ r.θ (ribbon t).θ :=
  (r.existsUnique_model_iff_of_unique_pivot Model ℂ ribbon
    (unique_pivot h)).mpr (braided_normal_form h)

theorem exists_ribbon : Nonempty (RibbonStructure C) :=
  ⟨(ribbon (parameter h)).pullback (comparison h).some.equiv.functor⟩

theorem positive (r : RibbonStructure C) :
    letI := BraidedFusionCategory.ofExisting ℂ C
    PositiveRibbon r := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let := unique_pivot h
  let F := (comparison h).some.equiv.functor
  exact (action (parameter h)).positive.of_preservesTwist F
    (r.map_of_unique_pivot (ribbon _) F)

theorem not_modular (r : RibbonStructure C) : ¬ r.IsModular ℂ :=
  let := BraidedFusionCategory.ofExisting ℂ C
  mt (r.isMugerNondegenerate_of_isModular ℂ) (not_nondegenerate h)

/-- The underlying tensor realization of any braiding belongs to this one class. -/
theorem tensor : IsTensorEquivalent ℂ C (FDRep ℂ (DihedralGroup 5)) :=
  ((isBraidedEquivalent_iff_nonempty ..).mpr (comparison h)).isTensorEquivalent.trans
    (model_tensor _)

include k

theorem braided_iff : IsBraidedEquivalent ℂ C D ↔ parameter h = parameter k := by
  rw [isBraidedEquivalent_iff_nonempty]
  constructor
  · rintro ⟨E⟩
    exact (braided_iff_parameter h _).mp ⟨E.trans (comparison k).some⟩
  · intro w
    exact ⟨((braided_iff_parameter h _).mpr w).some.trans (comparison k).some.symm⟩

theorem ribbon_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ parameter h = parameter k := by
  let := unique_pivot h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (braided_iff h k)

end CatLib.RankFour.RepD10
