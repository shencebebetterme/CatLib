/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:33:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.FusionCategory.Grading.DisjointRestriction
public import CatLib.TensorCategory.Tannaka.Reconstruction

/-! # The Tannakian obstruction to descending a perfect subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FiniteGroupRepresentations
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  neutralCarriersFusion Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 600000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
  {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [Category.{u} D] [BraidedFusionCategory k D] [Fintype (SimpleClass D)]
  (γ : FusionGrading k C G) (hf : γ.IsFaithful)
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "L" => γ.neutralRepresentation
local notation "P" => γ.neutralCarriers

include hf in
theorem perfect_step (j : LinearBraidedEmbedding k D (Center C))
    (perfect : ∀ X : D, adjointSubcategory (⊤ : ObjectProperty D) X)
    (no : ¬ HasNontrivialTannakianSubcategory k D) :
    Nonempty (LinearBraidedEmbedding k D (Center (B))) := by
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := SimpleClass.fintype k (Center C)
  let := j.ff.faithful
  let := Semisimple.isRightAdjoint k j.F (IsMultifusionCategory.semisimple (k := k))
  let ρ : LinearBraidedEmbedding k (FDRep k G) (Center C) :=
    { F := γ.representationFunctor, ff := γ.representationFullyFaithful hf }
  have tan : IsTannakian k (FDRep k G) := by
    apply (isTannakian_iff_exists_fdRep k _).mpr
    exact ⟨G,inferInstance,inferInstance,⟨LinearBraidedEquivalence.refl⟩⟩
  let T := FusionImage.classes k ρ.F ρ.ff
  let S := T.comapTensor j.F
  have pos : S.Tannakian := ClosedSimpleClasses.Tannakian.comap j.F
    (ClosedSimpleClasses.tannakian_image ρ tan)
  have eq : S = ClosedSimpleClasses.trivial k := by
    by_contra ne
    have gt := ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne S.trivial_le (Ne.symm ne))
    rw [ClosedSimpleClasses.fpDim_trivial] at gt
    exact no (pos.nontrivial gt)
  apply γ.perfect_descent hf j perfect
  intro X hx hx'
  have h := (T.comapTensor_property j.F X).mpr ((FusionImage.property k ρ.F ρ.ff _).mpr hx')
  rw [show T.comapTensor j.F = _ from eq] at h
  have e : SimpleClass.of X = fusionUnitClass k :=
    h _ ⟨(SimpleClass.repOfIso X).hom,(isIso_iff_nonzero _).mp inferInstance⟩
  exact ⟨(SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep e) ≪≫
    fusionUnitClassRepIso k⟩

end CatLib.FusionGrading
