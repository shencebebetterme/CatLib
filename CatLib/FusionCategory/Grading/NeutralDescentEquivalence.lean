/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:35:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralDescentDimension
public import CatLib.FusionCategory.TransparentDescent
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # The neutral center as a braided de-equivariantization (EGNO 8.23.11)

For a faithful grading, restriction to the neutral component extends along
free induction to a dominant braided tensor functor. The equality of the two
Frobenius–Perron dimensions makes this functor an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter FiniteGroupRepresentations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center neutralCarriersFusion
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "Alg" => Deequivariantization.algebra γ.neutralRepresentation
local notation "Mods" => Deequivariantization.Modules γ.neutralRepresentation
local notation "H" => γ.neutralRestriction
local instance : RigidCategory E := γ.neutralCarriersFusion.rigid

theorem neutralRestriction_exact : PreservesFiniteLimits H ∧ PreservesFiniteColimits H :=
  Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) (H)

omit [CharZero k] in
/-- The image of the function algebra centralizes the whole neutral center,
by dominance of restriction and closure under subquotients. -/
theorem neutralFunctionImage_transparent (Z : Center B) : Centralizes Z ((H).obj (Alg).X) :=
  γ.neutralRestriction_dominant.transparent_image (H)
    (γ.neutralRepresentation_centralizes (functionAlgebra k G).X) Z

/-- The descended restriction has the canonical braided tensor structure
on modules over the transparent function algebra. -/
@[instance_reducible] def neutralDescentBraided (hf : γ.IsFaithful) :
    letI := γ.neutralDescentSource hf
    γ.neutralDescent.Braided := by
  letI := γ.neutralDescentSource hf
  have := (neutralRestriction_exact γ).2
  letI : IsCommMonObj (Alg).X := Functor.isCommMonObj_obj (F := γ.neutralRepresentation)
    (M := (functionAlgebra k G).X)
  let a := CommMon.mk (Alg).X
  let tr := γ.neutralRepresentation_centralizes (functionAlgebra k G).X
  let sep := (functionAlgebra_separable k G).map γ.neutralRepresentation (functionAlgebra k G).X
  exact RightModules.augmentedExtensionBraided (H) a tr γ.neutralFunctionImage_transparent γ.restrictionCharacter sep

/-- EGNO 8.23.11. The de-equivariantization of the centralizer of Rep(G)
in Z(C) is braided tensor equivalent over k to the center of the neutral component. -/
def neutralCenterEquivalence (hf : γ.IsFaithful) :
    letI := γ.neutralDescentSource hf
    LinearBraidedEquivalence k Mods (Center B) := by
  letI := γ.neutralDescentSource hf
  letI := (γ.neutralRepresentationFullyFaithful hf).full
  letI := (γ.neutralRepresentationFullyFaithful hf).faithful
  let et := Deequivariantization.functionAlgebra_connectedEtale γ.neutralRepresentation
  letI := et.1.1
  let tr := γ.neutralRepresentation_centralizes (functionAlgebra k G).X
  exact RightModules.augmentedEquivalence (k := k) (A := (Alg).X) (H) tr et
    γ.neutralRestriction_dominant γ.restrictionCharacter
    ((RightModules.globalFPDim k (Alg).X et).symm.trans (γ.neutralDescent_globalFPDim hf))

end CatLib.FusionGrading
