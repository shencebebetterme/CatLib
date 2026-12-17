/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:29:25 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Centralizer
public import CatLib.Modular.MugerNondegeneracy

/-! # Recovering the neutral Müger center

The centralizer of `(C₁)ᴳ` is the canonical representation subcategory `E`
exactly when `C₁` is nondegenerate. Neither implication needs the grading to
be faithful. The proof tests monodromy on induced objects.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib
open EquivariantObject
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]

include k in
/-- It suffices to show that every transparent object is a sum of tensor units. -/
theorem isMugerNondegenerate_iff_le :
    IsMugerNondegenerate C ↔ braidedCentralizer (⊤ : ObjectProperty C) ≤ IsSumOfTensorUnits := by
  refine ⟨fun h => le_of_eq h, fun h => le_antisymm h ?_⟩
  intro X hx
  rw [← centralizerClasses_property k]
  exact (ClosedSimpleClasses.property_le_iff _ _).mpr (ClosedSimpleClasses.trivial_le _)
    X ((ClosedSimpleClasses.trivial_property X).mpr hx)

include k in
/-- The same condition on simple supports is `C' = Vec`. -/
theorem isMugerNondegenerate_iff_centralizer_top :
    IsMugerNondegenerate C ↔
      (⊤ : ClosedSimpleClasses k C).centralizer = ClosedSimpleClasses.trivial k := by
  rw [isMugerNondegenerate_iff_le k, le_antisymm_iff, ← ClosedSimpleClasses.property_le_iff,
    centralizerClasses_property, ClosedSimpleClasses.property_top]
  refine ⟨fun h => ⟨?_, ClosedSimpleClasses.trivial_le _⟩, fun h X hx => ?_⟩
  · exact fun X hx => (ClosedSimpleClasses.trivial_property X).mpr (h X hx)
  · exact (ClosedSimpleClasses.trivial_property X).mp (h.1 X hx)
end

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]
  [Fintype G] [NeZero (Fintype.card G : k)]

namespace CrossedBraiding

variable {γ : FusionGrading k C G} (B : CrossedBraiding γ)

/-- The representation subcategory lies in the neutral equivariant objects. -/
theorem unitClasses_le_neutralEquivariants (γ : FusionGrading k C G) :
    unitClasses k G C ≤ γ.neutralEquivariants := by
  intro i hi
  exact (ClosedSimpleClasses.property_le_iff _ _).mpr γ.neutralClasses.trivial_le _ hi

/-- Centralizing all neutral equivariant objects forces the carrier to be a
transparent object of `C₁`. -/
theorem transparent_carrier (Y : EquivariantObject G C)
    (h : letI := B.gaugedFusion
         γ.neutralEquivariants.centralizer.property Y) :
    letI := B.neutralBraided
    ∃ hy : γ.component k C 1 Y.obj, braidedCentralizer (⊤ : ObjectProperty (γ.Component 1))
      (⟨Y.obj,hy⟩ : γ.Component 1) := by
  let := B.gaugedFusion
  let := B.neutralBraided
  have le : γ.neutralEquivariants.centralizer ≤ γ.neutralEquivariants :=
    (ClosedSimpleClasses.centralizer_antitone (unitClasses_le_neutralEquivariants γ)).trans_eq
      B.centralizer_unitClasses
  have hy := (γ.neutralEquivariants_property Y).mp
    ((ClosedSimpleClasses.property_le_iff _ _).mpr le Y h)
  refine ⟨hy, fun X _ => Centralizes.symm ?_⟩
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property] at h
  exact (B.induction_centralizes_iff X Y hy).mp (h _
    ((γ.neutralEquivariants_property _).mpr (B.induction_neutral X.property))).symm

/-- The centralizer of `(C₁)ᴳ` consists exactly of equivariant objects
with carrier in the Müger center of `C₁`. -/
theorem centralizes_neutral_iff (Y : EquivariantObject G C) :
    letI := B.gaugedFusion
    letI := B.neutralBraided
    γ.neutralEquivariants.centralizer.property Y ↔
      ∃ hy : γ.component k C 1 Y.obj, braidedCentralizer (⊤ : ObjectProperty (γ.Component 1))
        (⟨Y.obj,hy⟩ : γ.Component 1) := by
  let := B.gaugedFusion
  let := B.neutralBraided
  refine ⟨B.transparent_carrier Y, ?_⟩
  rintro ⟨hy, tr⟩
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
  intro Z hz
  have h := (γ.neutralEquivariants_property Z).mp hz
  apply (B.centralizes_iff Y Z).mpr
  rw [B.exchange_neutral hy, B.exchange_neutral h]
  exact congrArg (fun f => f.hom) (tr ⟨Z.obj,h⟩ trivial)

/-- Neutral nondegeneracy is equivalent to the reverse centralizer identity
`((C₁)ᴳ)' = E` inside the gauged category. -/
theorem neutral_nondegenerate_iff :
    letI := B.gaugedFusion
    letI := B.neutralBraided
    IsMugerNondegenerate (γ.Component 1) ↔
      γ.neutralEquivariants.centralizer = unitClasses k G C := by
  let := B.gaugedFusion
  let := B.neutralBraidedFusion
  let := B.neutralBraided
  let F := (γ.component k C 1).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  constructor
  · intro nd
    apply le_antisymm _ ((ClosedSimpleClasses.le_centralizer_iff ..).mpr B.centralizer_unitClasses.ge)
    rw [← ClosedSimpleClasses.property_le_iff]
    intro Y h
    obtain ⟨hy, tr⟩ := B.transparent_carrier Y h
    apply (unitClasses_property Y).mpr
    exact (isSumOfTensorUnits_map_iff F ff (⟨Y.obj,hy⟩ : γ.Component 1)).mpr
      ((congrFun nd _).mp tr)
  · intro eq
    apply (isMugerNondegenerate_iff_le k).mpr
    intro X tr
    have mem : (unitClasses k G C).property ((induction G C).obj X.obj) := by
      rw [← eq, ClosedSimpleClasses.centralizer, centralizerClasses_property]
      intro Y hy
      have h := (γ.neutralEquivariants_property Y).mp hy
      exact (B.induction_centralizes_iff X Y h).mpr (tr _ trivial)
    have mono : Mono (inductionι G X.obj) :=
      ⟨fun a b h => by simpa using congrArg (· ≫ inductionπ G X.obj) h⟩
    apply (isSumOfTensorUnits_map_iff F ff X).mp
    apply (ClosedSimpleClasses.trivial_property (k := k) X.obj).mp
    exact (ClosedSimpleClasses.trivial k).property.prop_of_mono (inductionι G X.obj)
      ((ClosedSimpleClasses.trivial_property _).mpr ((unitClasses_property _).mp mem))

end CrossedBraiding
end CatLib
