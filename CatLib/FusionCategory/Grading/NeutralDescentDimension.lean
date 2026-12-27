/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:27:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralDescentFusion
public import CatLib.TensorCategory.Crossed.Faithful
public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.Models.FiniteGroupRepresentations.Dimension

/-! # Dimensions in the de-equivariantization of the neutral centralizer

The canonical copy of Rep(G) has dimension |G|, so its centralizer in Z(C)
has dimension FPdim(C)² / |G|. Passing to modules over the function algebra
divides by |G| a second time, giving the dimension of Z(C₁) (EGNO 8.23.11).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
section
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory
local notation "B" => γ.Component 1

/-- The FP dimension computed inside the neutral component agrees with the
sum over neutral simple labels in the ambient category. -/
theorem globalFPDim_neutral_eq : fusionGlobalFPDim (C := B) k = γ.neutralClasses.fpDim := by
  let := SimpleClass.fintype k B
  let I := (γ.component k C 1).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful I
  have eq : FusionImage.classes k I ff = γ.neutralClasses := by
    apply SetLike.ext
    intro i
    change I.essImage i.rep ↔ γ.degree i = 1
    rw [← γ.component_simple_rep]
    exact ⟨fun ⟨Y,⟨e⟩⟩ => (γ.component k C 1).prop_of_iso e Y.property,
      fun h => ⟨⟨_,h⟩,⟨Iso.refl _⟩⟩⟩
  rw [← eq, FusionImage.fpDim]

end

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center neutralCarriersFusion
local notation "P" => γ.neutralCarriers
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "M" => Deequivariantization.Modules γ.neutralRepresentation

local instance : RigidCategory E := γ.neutralCarriersFusion.rigid

omit [CharZero k] in
/-- The essential image of the neutral-carrier inclusion is the centralizer of
the canonical representations in the center. -/
theorem neutralCarriers_essImage_iff_centralizes (W : Center C) :
    (P).ι.essImage W ↔ ∀ X, Centralizes (γ.representationFunctor.obj X) W := by
  change (P).ι.essImage W ↔ ∀ X : FDRep k G, Centralizes (γ.representationObject X) W
  rw [γ.centralizes_all_representations_iff]
  exact ⟨fun ⟨Y,⟨e⟩⟩ => (γ.component k C 1).prop_of_iso ((Center.forget C).mapIso e) Y.property,
    fun h => ⟨⟨_,h⟩,⟨Iso.refl _⟩⟩⟩

/-- Müger's centralizer formula determines the dimension before de-equivariantization. -/
theorem card_mul_globalFPDim_neutralCarriers (hf : γ.IsFaithful) :
    (Fintype.card G : ℝ) * fusionGlobalFPDim (C := E) k = fusionGlobalFPDim (C := C) k ^ 2 := by
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := SimpleClass.fintype k (Center C)
  let := SimpleClass.fintype k (FDRep k G)
  let := SimpleClass.fintype k E
  let F := γ.representationFunctor
  let I := (P).ι
  let ff := γ.representationFullyFaithful hf
  let ii := Functor.FullyFaithful.ofFullyFaithful I
  have eq := (FusionImage.classes k F ff).fpDim_mul_centralizer_of_ambient_nondegenerate (isMugerNondegenerate_center k)
  rw [FusionImage.centralizer_eq k F ff I ii γ.neutralCarriers_essImage_iff_centralizes, FusionImage.fpDim, FusionImage.fpDim,
    FiniteGroupRepresentations.globalFPDim, Nat.card_eq_fintype_card, globalFPDim_center] at eq
  exact eq

/-- In the neutral centralizer the image of the regular function algebra has dimension |G|. -/
theorem neutralFunctionAlgebra_fpDim :
    fusionFPDim k (Deequivariantization.algebra γ.neutralRepresentation).X = Fintype.card G := by
  let F := γ.neutralRepresentation
  change fusionFPDim k (F.obj (FiniteGroupRepresentations.functions k G)) = _
  rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm) (Functor.Monoidal.εIso F).symm,
    FiniteGroupRepresentations.fusionFPDim_eq_finrank,
    Module.finrank_eq_nat_card_basis (Pi.basisFun k G), Nat.card_eq_fintype_card]

/-- The de-equivariantized centralizer has exactly the FP dimension of the neutral center. -/
theorem neutralDescent_globalFPDim (hf : γ.IsFaithful) :
    letI := γ.neutralDescentSource hf
    letI := (γ.neutralDescentSource hf).monoidalPreadditive
    fusionGlobalFPDim (C := M) k = fusionGlobalFPDim (C := Center B) k := by
  let := (γ.neutralRepresentationFullyFaithful hf).full
  let := (γ.neutralRepresentationFullyFaithful hf).faithful
  let := γ.neutralDescentSource hf
  let := (γ.neutralDescentSource hf).monoidalPreadditive
  let A := (Deequivariantization.algebra γ.neutralRepresentation).X
  have et := Deequivariantization.functionAlgebra_connectedEtale γ.neutralRepresentation
  have mods := RightModules.globalFPDim k A et
  rw [mods, γ.neutralFunctionAlgebra_fpDim, globalFPDim_center, γ.globalFPDim_neutral_eq]
  have eq := γ.card_mul_globalFPDim_neutralCarriers hf
  rw [γ.faithful_iff_fpDim.mp hf, mul_pow] at eq
  have nz : (Fintype.card G : ℝ) ≠ 0 := by positivity
  apply (div_eq_iff nz).mpr
  apply (mul_left_cancel₀ nz)
  rw [eq]
  ring

/-- The dominant descent functor is an equivalence as soon as its linear tensor
structure is installed. -/
theorem neutralDescent_isEquivalence (hf : γ.IsFaithful) :
    letI := γ.neutralDescentSource hf
    ∀ [γ.neutralDescent.Monoidal] [γ.neutralDescent.Additive] [γ.neutralDescent.Linear k],
      γ.neutralDescent.IsEquivalence := by
  let := γ.neutralDescentSource hf
  intro _ _ _
  exact (isEquivalence_iff_globalFPDim_of_dominant k γ.neutralDescent γ.neutralDescent_dominant).mpr
    (γ.neutralDescent_globalFPDim hf)

end CatLib.FusionGrading
