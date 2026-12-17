/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:29:21 +08:00
-/
module

public import CatLib.FusionCategory.Witt.LagrangianTrivialization
public import CatLib.FusionCategory.Grading.SmallIntegralComponents
public import CatLib.FusionCategory.Dimension.MoritaIntegrality
public import CatLib.FusionCategory.Center.EquivalentDimensions
public import CatLib.FusionCategory.Grading.CentralGrading
public import CatLib.FusionCategory.Pointed.GroupSubcategory
public import CatLib.FusionCategory.MugerLattice

/-! # The integral criterion for group-theoretical categories

Following DGNO, Theorem 4.8, pass to the even part of a symmetric
subcategory of the center. Trivialize this Tannakian subcategory on a
Morita partner by extending its function algebra to a Lagrangian algebra.
The resulting faithful grading has components of dimension at most two.
Integrality forces every simple in those components to be invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v w
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
section
variable {C : Type v} [Category.{w} C] [FusionCategory k C]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- A central copy of Rep(G) of dimension strictly greater than FPdim(C)/4
already suffices for an integral C to be group-theoretical. -/
theorem groupTheoretical_of_large_central_representation {G : Type u} [Group G] [Fintype G]
    (F : FDRep k G ⥤ Center C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (integral : IsIntegralFusion (C := C) k)
    (small : fusionGlobalFPDim (C := C) k < 4 * Nat.card G) : IsGroupTheoreticalFusion k C := by
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨M, e, sums⟩ := exists_partner_trivializing_representation F
  let := SimpleClass.fintype k M.carrier
  obtain ⟨γ, hf⟩ := CentralFiber.exists_grading (F ⋙ e.equiv.functor) sums
  have hm := e.symm.moritaOfCenters.integral integral
  have eq := FusionCenter.globalFPDim_of_center_equivalence k e.equiv
  exact groupTheoretical_of_pointedPartner
    (γ.pointed_of_integral_small_components hf hm (eq ▸ small)) (HaveEquivalentCenters.ofLinear e)

/-- EGNO 9.13.8, the reverse implication including even dimension. -/
theorem groupTheoretical_of_selfCentralizing
    {A : Type*} [Category* A] [FusionCategory k A] [SymmetricCategory A]
    (F : A ⥤ Center C) [F.Braided] [F.Additive] [IsTensorFunctor k F] [F.Full]
    (self : F.essImage = braidedCentralizer F.essImage)
    (integral : IsIntegralFusion (C := C) k) : IsGroupTheoreticalFusion k C := by
  let := SimpleClass.fintype k A
  let := SimpleClass.fintype k (Center C)
  have square := FusionImage.globalFPDim_sq_of_selfCentralizing k F
    (Functor.FullyFaithful.ofFullyFaithful F) (isMugerNondegenerate_center k) self
  rw [globalFPDim_center k] at square
  have eq : fusionGlobalFPDim (C := A) k = fusionGlobalFPDim (C := C) k := by
    nlinarith [one_le_fusionGlobalFPDim k A, one_le_fusionGlobalFPDim k C]
  obtain ⟨G, _, _, J, ⟨_⟩, _, _, _, _, h⟩ := exists_representation_of_index_le_two k A
  apply groupTheoretical_of_large_central_representation k (J ⋙ F) integral
  linarith [one_le_fusionGlobalFPDim k C]

/-- The subcategory formulation of the reverse implication. -/
theorem groupTheoretical_of_selfCentralizing_subcategory
    (S : ClosedSimpleClasses k (Center C)) (self : S = S.centralizer)
    (integral : IsIntegralFusion (C := C) k) : IsGroupTheoreticalFusion k C := by
  let := SimpleClass.fintype k (Center C)
  let := S.fusionCategory
  let : SymmetricCategory S.Category := by
    refine { symmetry := ?_ }
    intro X Y
    apply ObjectProperty.hom_ext
    have hx := (ClosedSimpleClasses.property_le_iff _ _).mpr self.le X.obj X.property
    rw [ClosedSimpleClasses.centralizer, centralizerClasses_property] at hx
    exact hx Y.obj Y.property
  let := isTensorFunctor_of_fusion k S.property.ι
  apply groupTheoretical_of_selfCentralizing k S.property.ι _ integral
  have image : S.property.ι.essImage = S.property := by
    ext X
    constructor
    · rintro ⟨Y, ⟨e⟩⟩
      exact S.property.prop_of_iso e Y.property
    · exact fun h => ⟨⟨X,h⟩, ⟨Iso.refl _⟩⟩
  rw [image, ← centralizerClasses_property k]
  exact congrArg ClosedSimpleClasses.property self

end

variable {C : Type v} [Category.{u} C] [FusionCategory k C]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- EGNO 9.13.8 (DGNO 4.8). An integral fusion category is group-theoretical
exactly when its center contains a self-centralizing fusion subcategory. -/
theorem groupTheoretical_iff_selfCentralizing (integral : IsIntegralFusion (C := C) k) :
    IsGroupTheoreticalFusion k C ↔ ∃ S : ClosedSimpleClasses k (Center C), S = S.centralizer := by
  refine ⟨fun h => ?_, fun ⟨S, self⟩ => groupTheoretical_of_selfCentralizing_subcategory k S self integral⟩
  obtain ⟨G, _, _, F, _, _, _, _, lag⟩ := IsGroupTheoreticalFusion.hasLagrangianRepresentation k h
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := FiniteGroupRepresentations.symmetricFusionStructure k G
  let : RigidCategory (FDRep k G) := FiniteGroupRepresentations.rigid k G
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let S := FusionImage.classes k F ff
  have image : S.property = F.essImage := funext fun X => propext (FusionImage.property k F ff X)
  refine ⟨S, le_antisymm ?_ ?_⟩ <;>
    rw [← ClosedSimpleClasses.property_le_iff, ClosedSimpleClasses.centralizer,
      centralizerClasses_property, image]
  · exact lag.2.le
  · exact lag.2.ge

end CatLib
