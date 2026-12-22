/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:07:36 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Parity
public import CatLib.FusionCategory.Grading.FixedOrbit
public import CatLib.FusionCategory.Grading.NeutralPointed
public import CatLib.FusionCategory.Pointed.Classification
public import CatLib.FusionCategory.Pointed.BraidImage
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence

/-! # The neutral part of a Tambara–Yamagami center -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory FusionCenter FusionGrading
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
variable {A : Type} [AddCommGroup A] [DecidableEq A]
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category.{0} C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (e : Label A ≃ SimpleClass C)
    (hmul : ∀ a b c : Label A, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c)
local notation "γ" => parityGrading k e hmul
local notation "B" => FusionGrading.Component (parityGrading k e hmul) 1
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center neutralCarriersFusion

/-- The neutral component has pointed center. The odd object trivializes the
associator of the pointed neutral category through its internal endomorphisms. -/
theorem even_center_pointed [Finite A] : IsPointedTensorCategory (C := Center B) := by
  let I := ((γ).component k C 1).ι
  let l := evenLabels k e hmul
  have u : Nonempty ((l 1).rep ≅ 𝟙_ B) := by
    refine ⟨I.preimageIso (evenRep k e hmul 1 ≪≫ ?_)⟩
    exact eqToIso (congrArg SimpleClass.rep (unit_eq_of_fusion k e hmul)) ≪≫ fusionUnitClassRepIso k
  have v (g h : Multiplicative A) : Nonempty ((l (g*h)).rep ≅ (l g).rep ⊗ (l h).rep) :=
    ⟨I.preimageIso (evenRep k e hmul (g*h) ≪≫
      (group_tensor k e hmul g.toAdd (.grp h.toAdd)).some.symm ≪≫
      (evenRep k e hmul g ⊗ᵢ evenRep k e hmul h).symm)⟩
  obtain ⟨ω,hω,E,lin,⟨mon⟩,lines⟩ := PointedFusionCategory.reconstructWithLabels k
    (split_of_isAlgClosed (B) k) (IsMultifusionCategory.semisimple k) l u v
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨z⟩ := (HaveEquivalentCenters.ofTensorEquivalence (k := k) E).nonempty_linearBraidedEquivalence
  apply (pointed_iff_of_monoidal_equivalence z.equiv).mp
  apply TwistedGradedVec.pointed_center_of_fixed hω (E.functor ⋙ I) (e .duality)
  intro g
  exact ⟨((I.mapIso (lines g).some ≪≫ evenRep k e hmul g) ⊗ᵢ Iso.refl _) ≪≫
    (group_tensor k e hmul g.toAdd .duality).some⟩

local instance : RigidCategory (γ).neutralCarriers.FullSubcategory :=
  (γ).neutralCarriersFusion.rigid

/-- Naidu–Rowell, Proposition 5.3, directly from the fusion table. -/
theorem neutral_groupTheoretical [Finite A] :
    IsGroupTheoreticalFusion k (γ).neutralCarriers.FullSubcategory :=
  (γ).groupTheoretical_neutral (parity_faithful k e hmul) (even_center_pointed k e hmul)

theorem neutral_propertyF [Finite A] : ArtinBraid.PropertyF (γ).neutralCarriers.FullSubcategory :=
  (neutral_groupTheoretical k e hmul).propertyF

end CatLib.TambaraYamagami
