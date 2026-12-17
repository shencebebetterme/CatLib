/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:35:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralDescentDimension
public import CatLib.TensorCategory.Condensation.AugmentedBraiding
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
local notation "A" => Deequivariantization.algebra γ.neutralRepresentation
local notation "Mods" => Deequivariantization.Modules γ.neutralRepresentation
local notation "H" => γ.neutralRestriction
local instance : RigidCategory E := γ.neutralCarriersFusion.rigid

theorem neutralRestriction_exact : PreservesFiniteLimits H ∧ PreservesFiniteColimits H := by
  apply ((Functor.exact_tfae H).out 1 4).mp
  intro S hs
  let := FusionCategory.projective k S.X₁
  let := injective_of_projective S.X₁
  exact (hs.splittingOfInjective.map H).shortExact

omit [CharZero k] [Fintype G] in
private theorem restriction_faithful : (H).Faithful where
  map_injective eq := γ.neutralCarriers.hom_ext (Center.ext _ _ (congrArg (fun t => t.f.hom) eq))

omit [CharZero k] in
/-- The image of the function algebra centralizes the whole neutral center,
by dominance of restriction and closure under subquotients. -/
theorem neutralFunctionImage_transparent (Z : Center B) : Centralizes Z ((H).obj (A).X) := by
  have := γ.restriction_faithful
  obtain ⟨X,T,j,p,hj,hp⟩ := γ.neutralRestriction_dominant Z
  have tr := (centralizes_map_iff (H) X (A).X).mpr
    (γ.neutralRepresentation_centralizes (functionAlgebra k G).X X)
  let A' := (H).obj (A).X
  let := (tensorLeftAdjunction A' A'ᘁ).isRightAdjoint
  let := (tensorLeftAdjunction (ᘁA') A').isLeftAdjoint
  have : Mono (A' ◁ j) := (tensorLeft A').map_mono j
  have : Epi (A' ◁ p) := (tensorLeft A').map_epi p
  exact ((tr.symm.of_mono_right j).of_epi_right p).symm

/-- The descended restriction has the canonical braided tensor structure
on modules over the transparent function algebra. -/
@[instance_reducible] def neutralDescentBraided (hf : γ.IsFaithful) :
    letI := γ.neutralDescentSource hf
    γ.neutralDescent.Braided := by
  letI := γ.neutralDescentSource hf
  have := (neutralRestriction_exact γ).2
  letI : IsCommMonObj (A).X := Functor.isCommMonObj_obj (F := γ.neutralRepresentation)
    (M := (functionAlgebra k G).X)
  let a := CommMon.mk (A).X
  let tr := γ.neutralRepresentation_centralizes (functionAlgebra k G).X
  let sep := (functionAlgebra_separable k G).map γ.neutralRepresentation (functionAlgebra k G).X
  exact RightModules.augmentedExtensionBraided (H) a tr γ.neutralFunctionImage_transparent γ.restrictionCharacter sep

/-- EGNO 8.23.11. The de-equivariantization of the centralizer of Rep(G)
in Z(C) is braided tensor equivalent over k to the center of the neutral component. -/
def neutralCenterEquivalence (hf : γ.IsFaithful) :
    letI := γ.neutralDescentSource hf
    LinearBraidedEquivalence k Mods (Center B) := by
  letI := γ.neutralDescentSource hf
  letI := γ.neutralDescentBraided hf
  let s := RightModules.augmentedMonadAction (H) (A) γ.restrictionCharacter
  letI : ((rightModuleMonad (A).X) : E ⥤ E).Additive := inferInstanceAs (tensorRight (A).X).Additive
  letI : γ.neutralDescent.Additive := inferInstanceAs s.extension.Additive
  letI : γ.neutralDescent.Linear k := inferInstanceAs (s.extension.Linear k)
  letI := γ.neutralDescent_isEquivalence hf
  exact { equiv := γ.neutralDescent.asEquivalence
          braided := inferInstanceAs γ.neutralDescent.Braided
          additive := inferInstanceAs γ.neutralDescent.Additive
          linear := inferInstanceAs (γ.neutralDescent.Linear k) }

end CatLib.FusionGrading

