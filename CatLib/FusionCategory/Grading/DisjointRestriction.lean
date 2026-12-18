/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:29:56 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DisjointInduction
public import CatLib.FusionCategory.Grading.NeutralDescentEquivalence

/-! # Neutral restriction of an embedding disjoint from the grading representations -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section
variable {k D C R : Type*} [Field k] [IsAlgClosed k] [Category* D] [BraidedFusionCategory k D]
  [Category* C] [BraidedFusionCategory k C] [Category* R] [FusionCategory k R]
  (j : LinearBraidedEmbedding k D C)
  (L : R ⥤ C) [L.Monoidal] [L.Additive] [L.Linear k] (ff : L.FullyFaithful)

attribute [local instance] Abelian.hasFiniteBiproducts
theorem disjoint_of_simple (d : ∀ X : D, Simple X → L.essImage (j.F.obj X) → Nonempty (X ≅ 𝟙_ D))
    (i : SimpleClass C) (h : (FusionImage.classes k L ff).mem i)
    (g : (FusionImage.classes k j.F j.ff).mem i) : i = fusionUnitClass k := by
  let := SimpleClass.fintype k D
  let := Semisimple.isRightAdjoint k j.F (IsMultifusionCategory.semisimple (k := k))
  let := j.ff.faithful
  let := j.ff.full
  obtain ⟨X,⟨e⟩⟩ := (show j.F.essImage i.rep from g)
  obtain ⟨Y,⟨a⟩⟩ := (show L.essImage i.rep from h)
  let : Simple (j.F.obj X) := Simple.of_iso e
  obtain ⟨b⟩ := d X (j.F.simple_of_simple_obj X) ⟨Y,⟨a ≪≫ e.symm⟩⟩
  let u := e.symm ≪≫ j.F.mapIso b ≪≫ (Functor.Monoidal.εIso j.F).symm ≪≫
    (fusionUnitClassRepIso k).symm
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨u⟩
end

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
omit [Fintype (SimpleClass D)] in
/-- Restricting a neutral half-braiding is fully faithful on any
embedded subcategory meeting the grading representations trivially. -/
theorem restriction_embedding (j : LinearBraidedEmbedding k D (E))
    (d : ∀ X : D, Simple X → (L).essImage (j.F.obj X) → Nonempty (X ≅ 𝟙_ D)) :
    Nonempty (LinearBraidedEmbedding k D (Center (B))) := by
  let := SimpleClass.fintype k E
  let := (γ.neutralRepresentationFullyFaithful hf).full
  let := (γ.neutralRepresentationFullyFaithful hf).faithful
  let T := FusionImage.classes k (L) (γ.neutralRepresentationFullyFaithful hf)
  let A := (Deequivariantization.algebra (L)).X
  have ha : T.property A := (FusionImage.property k (L) _ _).mpr
    ((L).obj_mem_essImage (functionAlgebra k G).X)
  let ff := LocalModules.disjoint_free j T
    (disjoint_of_simple j (L) (γ.neutralRepresentationFullyFaithful hf) d)
    A ha (Deequivariantization.functionAlgebra_connectedEtale (L)).2
  let := γ.neutralDescentSource hf
  let e := γ.neutralCenterEquivalence hf
  let g : γ.neutralDescent.FullyFaithful := e.equiv.fullyFaithfulFunctor
  exact ⟨{ F := j.F ⋙ γ.neutralRestriction
           ff := (ff.comp g).ofIso (Functor.isoWhiskerLeft j.F γ.neutralDescentFreeIso) }⟩

include hf in
/-- A perfect braided subcategory missing the grading representations
embeds in the center of the smaller, neutral component. -/
theorem perfect_descent (j : LinearBraidedEmbedding k D (Center C))
    (perfect : ∀ X : D, adjointSubcategory (⊤ : ObjectProperty D) X)
    (d : ∀ X : D, Simple X → γ.representationFunctor.essImage (j.F.obj X) →
      Nonempty (X ≅ 𝟙_ D)) :
    Nonempty (LinearBraidedEmbedding k D (Center (B))) := by
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := SimpleClass.fintype k (Center C)
  let T := FusionImage.classes k γ.representationFunctor (γ.representationFullyFaithful hf)
  let S := FusionImage.classes k j.F j.ff
  have incl := T.disjoint_adjoint S (disjoint_of_simple j _ (γ.representationFullyFaithful hf) d)
  rw [show S.adjoint = S from ClosedSimpleClasses.image_perfect j perfect] at incl
  have neutral (X : D) : γ.neutralCarriers (j.F.obj X) := by
    apply (γ.centralizes_all_representations_iff _).mp
    intro V
    have h := (T.property_le_iff _).mpr incl _ ((FusionImage.property k _ _
      _).mpr (γ.representationFunctor.obj_mem_essImage V))
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property] at h
    exact h _ ((FusionImage.property k j.F j.ff _).mpr (j.F.obj_mem_essImage X))
  apply γ.restriction_embedding hf (j.restrict (P) neutral)
  rintro X hx ⟨V,⟨e⟩⟩
  exact d X hx ⟨V,⟨(P).ι.mapIso e⟩⟩

end CatLib.FusionGrading
