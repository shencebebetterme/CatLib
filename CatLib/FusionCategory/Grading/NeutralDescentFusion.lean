/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:25:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralDescent
public import CatLib.FusionCategory.Grading.TensorSupport
public import CatLib.FusionCategory.MugerCentralizer
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.FiniteSubcategory
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.CategoryTheory.Monad.LinearExtension

/-! # Fusion structures on the neutral centralizer and its de-equivariantization -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
set_option backward.isDefEq.respectTransparency false

/-- A tensor subcategory of a fusion category is again fusion, with its inherited structure. -/
@[instance_reducible] def IsTensorSubcategory.fusionOfAmbient
    (k : Type*) [Field k] {D : Type*} [Category* D] [FusionCategory k D]
    {P : ObjectProperty D} (h : IsTensorSubcategory P) : FusionCategory k P.FullSubcategory := by
  letI := h.finiteTensorCategory k
  haveI := h.preservesFiniteLimits_ι
  have inj (X : P.FullSubcategory) : Injective X := by
    let : Projective (P.ι.obj X) := FusionCategory.projective k _
    let : Injective (P.ι.obj X) := injective_of_projective (P.ι.obj X)
    constructor
    intro V W a b _
    refine ⟨P.ι.preimage (Injective.factorThru (P.ι.map a) (P.ι.map b)), P.ι.map_injective ?_⟩
    rw [P.ι.map_comp, P.ι.map_preimage, Injective.comp_factorThru]
  letI : IsFusionCategory k P.FullSubcategory := {
    semisimple X := FusionCenter.semisimple_of_injectives inj (LocallyFinite.finite_length (k := k) X) }
  exact FusionCategory.ofExisting k _

namespace FusionGrading
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "P" => γ.neutralCarriers
attribute [local instance] neutralFusionCategory

instance : γ.neutralRepresentation.Additive where
  map_add := (P).hom_ext γ.representationFunctor.map_add

instance : γ.neutralRepresentation.Linear k where
  map_smul f r := (P).hom_ext (γ.representationFunctor.map_smul r f)

instance : γ.neutralRestriction.Additive where map_add := by intros; rfl

instance : γ.neutralRestriction.Linear k where map_smul _ _ := rfl

/-- The lift of the graded representation embedding to its centralizer remains fully faithful. -/
def neutralRepresentationFullyFaithful (hf : γ.IsFaithful) : γ.neutralRepresentation.FullyFaithful where
  preimage f := (γ.representationFullyFaithful hf).preimage f.hom
  map_preimage f := (P).hom_ext ((γ.representationFullyFaithful hf).map_preimage f.hom)
  preimage_map f := (γ.representationFullyFaithful hf).preimage_map f

omit [Fintype G] in
/-- Each canonical representation belongs to the Müger center of the centralizer. -/
theorem neutralRepresentation_centralizes (V : FDRep k G) (Z : E) :
    Centralizes Z (γ.neutralRepresentation.obj V) :=
  (P).hom_ext (γ.centralizes_of_neutral Z.obj Z.property V).symm

/-- The objects obtained directly from the canonical representations of G. -/
def representationImage : ObjectProperty (Center C) := fun Z => ∃ V : FDRep k G, Z = γ.representationObject V

section Fusion
variable [CharZero k]
attribute [local instance] FusionCenter.centerRigid FusionCategory.center
local instance : BraidedFusionCategory k (Center C) := .ofExisting k _

/-- The full neutral-carrier category is the closed-simple centralizer of the representation image. -/
theorem centralizerClasses_representationImage :
    (centralizerClasses k γ.representationImage).property = γ.neutralCarriers := by
  rw [centralizerClasses_property]
  funext Z
  apply propext
  rw [show γ.neutralCarriers Z ↔ ∀ V : FDRep k G, Centralizes (γ.representationObject V) Z from
    (γ.centralizes_all_representations_iff Z).symm]
  exact ⟨fun h V => (h _ ⟨V,rfl⟩).symm, fun h _ ⟨V,e⟩ => e ▸ (h V).symm⟩

/-- Central objects with neutral underlying support form a tensor subcategory. -/
theorem neutralCarriers_isTensor : IsTensorSubcategory γ.neutralCarriers := by
  have : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass (Center C))
  rw [← γ.centralizerClasses_representationImage]
  exact (centralizerClasses k γ.representationImage).isTensor

/-- The neutral centralizer with the braiding inherited from Z(C). -/
@[instance_reducible] def neutralCarriersFusion : BraidedFusionCategory k E := by
  letI := γ.neutralCarriers_isTensor.fusionOfAmbient k
  exact .ofExisting k _

attribute [local instance] neutralCarriersFusion

/-- For a faithful grading the de-equivariantized centralizer is a braided fusion category. -/
@[instance_reducible] def neutralDescentSource (hf : γ.IsFaithful) :
    BraidedFusionCategory k (Deequivariantization.Modules γ.neutralRepresentation) := by
  letI := (γ.neutralRepresentationFullyFaithful hf).full
  letI := (γ.neutralRepresentationFullyFaithful hf).faithful
  exact Deequivariantization.braidedFusion γ.neutralRepresentation γ.neutralRepresentation_centralizes

end Fusion
end FusionGrading
end CatLib

