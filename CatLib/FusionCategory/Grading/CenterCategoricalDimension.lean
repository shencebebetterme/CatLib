/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:38:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralDescentEquivalence
public import CatLib.Models.FiniteGroupRepresentations.IntrinsicDimension
public import CatLib.FusionCategory.Dimension.CategoricalUnit

/-! # The dimension of the center of a faithfully graded fusion category (EGNO 8.23.12) -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center neutralCarriersFusion
local notation "P" => γ.neutralCarriers
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "M" => Deequivariantization.Modules γ.neutralRepresentation
local instance : RigidCategory E := γ.neutralCarriersFusion.rigid

/-- In the nondegenerate center, the categorical dimensions of the canonical
copy of Rep(G) and of its centralizer multiply to the dimension of Z(C). -/
theorem categoricalDim_center_eq_card_mul_neutralCarriers (hf : γ.IsFaithful)
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass E, i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = Fintype.card G * categoricalDimOfIso k t := by
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := SimpleClass.fintype k (Center C)
  let := SimpleClass.fintype k (FDRep k G)
  let F := γ.representationFunctor
  let I := (P).ι
  let ff := γ.representationFullyFaithful hf
  let ii := Functor.FullyFaithful.ofFullyFaithful I
  let : RigidCategory (FDRep k G) := (inferInstance : FusionCategory k (FDRep k G)).rigid
  let r := simpleDoubleDualIso (C := FDRep k G) k
  have eq := (FusionImage.classes k F ff).categoricalDim_mul_centralizer_eq_ambient s
  rw [(isMugerNondegenerate_iff_centralizer_top k).mp (isMugerNondegenerate_center k),
    inf_eq_right.mpr (ClosedSimpleClasses.trivial_le _), ClosedSimpleClasses.categoricalDim_trivial, mul_one,
    FusionImage.centralizer_eq k F ff I ii γ.neutralCarriers_essImage_iff_centralizes,
    FusionImage.categoricalDim k F ff r, FusionImage.categoricalDim k I ii t,
    FiniteGroupRepresentations.globalCategoricalDim] at eq
  exact eq.symm

/-- EGNO 8.23.12. The categorical dimension of Z(C) is |G|² times the
categorical dimension of the center of the neutral component. -/
theorem centerCategoricalDim_eq_card_sq_mul_neutral (hf : γ.IsFaithful)
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center B), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = (Fintype.card G : k)^2 * categoricalDimOfIso k t := by
  let := (γ.neutralRepresentationFullyFaithful hf).full
  let := (γ.neutralRepresentationFullyFaithful hf).faithful
  let := γ.neutralDescentSource hf
  let := (γ.neutralDescentSource hf).rigid
  let := (γ.neutralDescentSource hf).monoidalPreadditive
  let := SimpleClass.fintype k E
  let := SimpleClass.fintype k M
  let v := simpleDoubleDualIso (C := E) k
  let w := simpleDoubleDualIso (C := M) k
  let e := γ.neutralCenterEquivalence hf
  rw [γ.categoricalDim_center_eq_card_mul_neutralCarriers hf s v,
    Deequivariantization.categoricalDim_eq_card_mul_modules γ.neutralRepresentation v w,
    categoricalDimOfIso_equivalence k w t e.equiv, sq, mul_assoc]

end CatLib.FusionGrading
